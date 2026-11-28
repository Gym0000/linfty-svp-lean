import LinftySVP.Layered.Proofs.C5.WorkBitsSlide
import LinftySVP.Layered.Impl.ReduceBasis.TopWidths

/-! All outer round inputs and outputs obey the same bound in the original
basis. Sum one allowance per round and add the final size-reduction charge. -/
namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial FasterSVP.GDD26.A4Math
open private projected_block read_round blockLength_mono Profile.bind Profile.weaken profile_query
  profile_arithmetic profile_empty profile_pure LocalChange.calls LocalChange.work LocalChange.change
  input_columns ColumnBound columnBound_mono reduced_columns gs_le_column
  from LinftySVP.Layered.Proofs.C5.Cost
open private matRead from LinftySVP.Layered.Proofs.C5.Slide

private theorem select_at {x m r n} (hx : Large x) (B : Mat m r) (h : FullColRank B)
    (hr : 0 < r) (rn : r ≤ n) (w : width B ≤ x^120) :
    (selectCoeff B).out ≠ 0 ∧ zwidth (selectCoeff B).out ≤ x^32000 ∧
      Profile (selectCoeff B) exactMV (max 63 (blockLength n)) (x^(10^30)) := by
  obtain ⟨nz,mag⟩ := selected_bound B hr h
  have zw : zwidth (selectCoeff B).out ≤ x^32000 := by
    apply power_raise hx (approx_digits_at hx B h w hr _ (mag.trans ?_)) (by decide)
    apply mul_le_mul_of_nonneg_right _ (lambda1_nonneg B)
    nlinarith [sq_nonneg (r:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
  refine ⟨nz,zw,?_⟩
  by_cases small : r<64
  · have eq : selectCoeff B = query exactMV B := ite_eq_left small
    rw [eq] at zw ⊢
    change zwidth (exactMV B).out ≤ _ at zw
    exact profile_query exactMV B hr (by omega) h (by unfold arithmeticFee; cwork_fixed hx)
      (power_raise hx w (by decide))
  · have eq : selectCoeff B = shortVia exactMV B (blockLength r) := ite_eq_right small
    rw [eq]
    obtain ⟨l,u,_⟩ := block_range (by omega : 64 ≤ r)
    have sh := short_at (hx.pow (by decide : 1 ≤ 120)) exactMV B _ h w l u (mv_exact _)
    rw [←pow_mul] at sh
    exact Profile.weaken sh ((blockLength_mono rn).trans (Nat.le_max_right ..))
      (power_raise hx le_rfl (by decide))

private theorem round_at {x n} (hx : Large x) (B : RationalBasis n) (h : B.det ≠ 0)
    (j : Fin n) (nx : n ≤ x) (ws : width B ≤ x^8) (out : width (oneRound B j).out ≤ x^8) :
    Profile (oneRound B j) exactMV (max 63 (blockLength n)) (x^(10^31)) := by
  let M := projected B j
  let z := (selectCoeff M).out
  let U := (install M z).out
  let C := liftSuffix B j U
  let S := reduceSuffix C j.val
  let k := max 63 (blockLength n)
  let F := x^(10^30)
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero h
  have hr : 0 < n-j.val := by omega
  have range : j.val+(n-j.val) ≤ n := by omega
  have rx := (Nat.sub_le n j.val).trans nx
  have mw : width M ≤ x^120 := by
    rw [show M = block B j.val (n-j.val) from projected_block B j]
    exact block_bound hx B rank ws j.val _ range
  have hm : FullColRank M := by
    rw [show M = block B j.val (n-j.val) from projected_block B j]
    exact block_rank B rank j.val _ range
  obtain ⟨nz,zw,child⟩ := select_at hx M hm hr (Nat.sub_le ..) mw
  have ins := install_at hx M hm z nz hr nx rx (power_raise hx mw (by decide)) zw
  have uw := LocalChange.change ins
  change width (intMatrixRat U) ≤ _ at uw
  have cw := product_width hx _ _ nx nx nx ws (embed_bound hx (d := n) j.val U nx uw)
  change width C ≤ _ at cw
  rw [read_round] at out
  change width S ≤ _ at out
  let f := width B+width M
  let g := width B+width C+width S+width (intMatrixRat U)
  have f₁ : arithmeticFee f ≤ F := by dsimp only [f,F,arithmeticFee]; cwork_fixed hx
  have f₂ : arithmeticFee g ≤ F := by dsimp only [g,F,arithmeticFee]; cwork_fixed hx
  have tr : Profile (oneRound B j) exactMV k (F+(F+(F+(F+0)))) := by
    unfold oneRound
    simp only [matRead]
    apply Profile.bind (Profile.weaken (profile_arithmetic () exactMV k f) le_rfl f₁)
    apply Profile.bind child
    apply Profile.bind (profile_empty exactMV k F (LocalChange.calls ins) (power_raise hx (LocalChange.work ins) (by decide)))
    exact Profile.bind (Profile.weaken (profile_arithmetic () exactMV k g) le_rfl f₂)
      (f := fun _ => pure S) (profile_pure _ _ _)
  exact Profile.weaken tr le_rfl (by dsimp only [F]; cwork_fixed hx)

private theorem final_fee {x n} (hx : Large x) (B : RationalBasis n) (h : B.det ≠ 0)
    (nx : n ≤ x) (w : width B ≤ x^8) : arithmeticFee (width B+width (reduceSuffix B 0)) ≤ x^4096 := by
  let U := sizeReductionChange B 0
  let C := reduceSuffix B 0
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero h
  have cols := input_columns B (x^8) w
  have mag : ColumnBound C (2*x^8+n+1) := reduced_columns C (reduceSuffix_sizeReduced B 0 (by intros; omega)) _
    (fun i => (reduceSuffix_gs B 0 i) ▸ ((gs_le_column B rank i).trans (cols i)))
  have lim : 2*x^8+n+1 ≤ x^16 := by cwork_fixed hx
  have size := change_bound hx B rank U w (columnBound_mono mag lim)
  have out : width (reduceSuffix B 0) ≤ x^(20*(8+1)+16+64) := (Nat.le_add_right ..).trans size
  unfold arithmeticFee
  cwork_fixed hx

theorem outer_at {x n} (hx : Large x) (A : RationalBasis n) (h : ValidInput A) (w : width A ≤ x) :
    Profile (runReduction A) exactMV (max 63 (blockLength n)) (x^(10^32)) := by
  let k := max 63 (blockLength n)
  let F := x^(10^31)
  have nx : n ≤ x := by unfold width at w; omega
  have widths (i : ℕ) (hi : i ≤ n) : width (rounds A i).out ≤ x^8 :=
    (Impl.ReduceBasis.Top.round_widths_explicit A h i hi).trans (by cwork_fixed hx)
  have loop (i : ℕ) (hi : i ≤ n) : Profile (rounds A i) exactMV k (1+i*F) := by
    induction i with
    | zero => exact profile_empty _ _ _ rfl (by simp [rounds,paid,Run.work])
    | succ i ih =>
      have lt : i<n := by omega
      let B := (rounds A i).out
      let j : Fin n := ⟨i,lt⟩
      have hB := det_ne_zero_of_sameLattice (rounds_lattice A h.2 i lt.le) h.2
      have out : width (oneRound B j).out ≤ x^8 := by rw [←rounds_succ A lt]; exact widths _ hi
      have step := round_at hx B hB j nx (widths i lt.le) out
      have tr := Profile.bind (ih lt.le) (f := fun B => oneRound B j) step
      rw [rounds]
      simp only [dite_eq_left lt]
      exact Profile.weaken tr le_rfl (by change 1+i*F+F ≤ 1+(i+1)*F; rw [Nat.succ_mul]; omega)
  let B := (rounds A n).out
  let C := reduceSuffix B 0
  have fee := final_fee hx B (det_ne_zero_of_sameLattice (rounds_lattice A h.2 n le_rfl) h.2)
    nx (widths n le_rfl)
  have tr : Profile (runReduction A) exactMV k ((1+n*F)+arithmeticFee (width B+width C)) := by
    unfold runReduction
    simp only [matRead]
    exact Profile.bind (loop n le_rfl) (f := fun B => arithmetic (width B+width (reduceSuffix B 0)) (reduceSuffix B 0))
      (profile_arithmetic C _ _ _)
  apply Profile.weaken tr le_rfl
  change arithmeticFee (width B+width C) ≤ _ at fee
  dsimp only [F]
  cwork_fixed hx

end LinftySVP.Layered.Main.C5.WorkBits
