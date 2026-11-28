import LinftySVP.Layered.Proofs.C5.WorkBitsSlide

/-! The conditioner pays each prefix update from the same incoming size.
The output of a short-vector call is bounded by its geometric guarantee. -/
namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial FasterSVP.GDD26.A4Math
open private Profile.bind Profile.weaken profile_arithmetic profile_query profile_empty
  prefixAnswer prefixAnswer_bound LocalChange.work LocalChange.calls LocalChange.change lll_no_calls
  SlideState conditionerExponent profile_fold input_columns columnBound_mono conditionAt_unit
  conditionAt_columns lll_same_gs reduced_columns from LinftySVP.Layered.Proofs.C5.Cost
open private matRead rev_rank install_unit_all combine_unit embed_unit from LinftySVP.Layered.Proofs.C5.Slide
open private ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

private theorem condition_query {x m r d} (hx : Large x) (D : Mat m r) (h : FullColRank D)
    (dw : width D ≤ x^40000) (hr : 0 < r) (rd : r ≤ d) :
    let call := if r<4 then query basicMV D else shortVia basicMV D (half r)
    call.out ≠ 0 ∧ zwidth call.out ≤ x^11000000 ∧ Profile call basicMV (max 3 (half d)) (x^(10^32)) := by
  intro call
  obtain ⟨nz,mag⟩ := prefixAnswer_bound D hr h
  have zw : zwidth call.out ≤ x^11000000 :=
    power_raise hx (approx_digits_at hx D h dw hr _ mag) (by decide)
  refine ⟨nz,zw,?_⟩
  by_cases small : r < 4
  · have eq : call = query basicMV D := ite_eq_left small
    rw [eq] at zw ⊢
    change zwidth (basicMV D).out ≤ _ at zw
    exact profile_query basicMV D hr (by omega) h (by unfold arithmeticFee; cwork_fixed hx)
      (power_raise hx dw (by decide))
  · have eq : call = shortVia basicMV D (half r) := ite_eq_right small
    rw [eq]
    have sh := short_at (hx.pow (by decide : 1 ≤ 40000)) basicMV D (half r) h dw
      (by unfold half; omega) (by unfold half; omega) (basic_exact _)
    rw [←pow_mul] at sh
    exact Profile.weaken sh (by unfold half; omega) (power_raise hx le_rfl (by decide))

private theorem condition_step {x m d r} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (U : Change d) (hu : IsUnit U.det) (hr : 0 < r) (rd : r ≤ d)
    (ws : width B ≤ x) (us : width (intMatrixRat U) ≤ x^128) :
    Profile (conditionAt B U r) basicMV (max 3 (half d)) (x^(10^33)) := by
  let C := applyChange B U
  let P := block C 0 r
  let D := reverseDual P
  let call := if r<4 then query basicMV D else shortVia basicMV D (half r)
  let z := call.out
  let W := (install D z).out
  let X := returnDual W
  let Y := applyChange P X
  let T := (lll Y).out
  let A := combine U (embed 0 (combine X T))
  let k := max 3 (half d)
  let M := x^(10^32)
  have dm : m ≤ x := by unfold width at ws; omega
  have dd : d ≤ x := by unfold width at ws; omega
  have dr := rd.trans dd
  have cw := product_width hx B (intMatrixRat U) dm dd dd (power_one ws) us
  change width C ≤ _ at cw
  have hc := fullColRank_mul_intMatrix B h U hu
  have pw := block_bound hx C hc cw 0 r (by omega)
  change width P ≤ _ at pw
  have hp := block_rank C hc 0 r (by omega)
  have hd := rev_rank P hp
  have dw : width D ≤ x^40000 := power_raise hx (reverse_bound hx P hp pw) (by decide)
  obtain ⟨nz,zw,cp⟩ := condition_query hx D hd dw hr rd
  change zwidth z ≤ _ at zw
  change Profile call basicMV k M at cp
  have ins := install_at hx D hd z nz hr dm dr (power_raise hx dw (by decide)) zw
  have wu := install_unit_all D z
  have xu := (returnDual_spec P hp W wu).1
  have ww := LocalChange.change ins
  change width (intMatrixRat W) ≤ _ at ww
  have xw := return_bound hx W wu ww
  change width (intMatrixRat X) ≤ _ at xw
  have yw := product_width hx _ _ dm dr dr pw xw
  change width Y ≤ _ at yw
  have ll := lll_at hx Y (fullColRank_mul_intMatrix P hp X xu) yw
  have lw := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ll)
  have tw := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ll)
  change width (intMatrixRat T) ≤ _ at tw
  have xt := product_width hx _ _ dr dr dr xw tw
  rw [show intMatrixRat X * intMatrixRat T = intMatrixRat (combine X T) by simp only [combine,intMatrixRat,Matrix.map_mul]] at xt
  have aw := product_width hx _ _ dd dd dd us (embed_bound hx (d := d) 0 _ dd xt)
  rw [show intMatrixRat U * intMatrixRat (embed (d := d) 0 (combine X T)) = intMatrixRat A by
    simp only [A,combine,intMatrixRat,Matrix.map_mul]] at aw
  have unit : IsUnit A.det := combine_unit hu (embed_unit 0 (by omega) _ (combine_unit xu (lll_unit Y)))
  have tidy := tidy_at hx B h A unit dm dd (power_one ws) aw
  let f := width B+width C+width P+width D+width (intMatrixRat U)
  let g := width Y+width (intMatrixRat W)+width (intMatrixRat X)
  have f₁ : arithmeticFee f ≤ M := by dsimp only [f,M,arithmeticFee]; cwork_fixed hx
  have f₂ : arithmeticFee g ≤ M := by dsimp only [g,M,arithmeticFee]; cwork_fixed hx
  have tail : Profile (do
      let W ← install D z
      let X := returnDual W
      let Y := applyChange P X
      let _ ← arithmetic (width Y+width (intMatrixRat W)+width (intMatrixRat X)) ()
      let T ← lll Y
      C5.tidy B (combine U (embed 0 (combine X T)))) basicMV k (M+(M+(M+M))) := by
    apply Profile.bind (profile_empty basicMV k M (LocalChange.calls ins) (power_raise hx (LocalChange.work ins) (by decide)))
    apply Profile.bind (Profile.weaken (profile_arithmetic () basicMV k g) le_rfl f₂)
    exact Profile.bind (profile_empty basicMV k M (lll_no_calls Y) (power_raise hx lw (by decide)))
      (f := fun T => C5.tidy B (combine U (embed 0 (combine X T))))
      (profile_empty basicMV k M (LocalChange.calls tidy) (power_raise hx (LocalChange.work tidy) (by decide)))
  have tr : Profile (conditionAt B U r) basicMV k (M+(M+(M+(M+(M+M))))) := by
    unfold conditionAt
    simp only [matRead]
    apply Profile.bind (Profile.weaken (profile_arithmetic () basicMV k f) le_rfl f₁)
    have run := Profile.bind cp (f := fun z => do
      let W ← install D z
      let X := returnDual W
      let Y := applyChange P X
      let _ ← arithmetic (width Y+width (intMatrixRat W)+width (intMatrixRat X)) ()
      let T ← lll Y
      C5.tidy B (combine U (embed 0 (combine X T)))) tail
    by_cases small : r<4 <;> simpa only [small,↓reduceIte,call,D,P,C] using run
  exact Profile.weaken tr le_rfl (by dsimp only [M]; cwork_fixed hx)

theorem conditioner_at {x m d} (hx : Large x) (B : Mat m d) (h : FullColRank B) (ws : width B ≤ x) :
    Profile (conditioner B) basicMV (max 3 (half d)) (x^(10^34)) ∧
    width (intMatrixRat (conditioner B).out)+width (applyChange B (conditioner B).out) ≤ x^128 := by
  let k := max 3 (half d)
  let b := conditionerExponent x
  let dx := 2*d+1
  let a₀ := 2*x+d+d+1
  let L := (List.range d).reverse.take d
  have dd : d ≤ x := by unfold width at ws; omega
  have eb : b ≤ x^16 := by unfold b conditionerExponent; cwork_fixed hx
  have get (U : Change d) {a} (st : SlideState B U a) (ab : a ≤ b) :
      width (applyChange B U)+width (intMatrixRat U) ≤ x^128 :=
    power_raise hx (change_bound hx B h U (power_one ws) (columnBound_mono st.2 (ab.trans eb))) (by decide)
  have gs (i : Fin d) : ‖gs (applyChange B (lll B).out) i‖ ≤ (2:ℝ)^(2*x+d) := by
    have g := lll_same_gs B h 1 (by simp) (2*x) (input_columns B x ws) i
    rwa [ArithmeticProof.initial_basis] at g
  have start : SlideState B (lll B).out a₀ := ⟨lll_unit B,reduced_columns _ (lll_stops B h).2 _ gs⟩
  have ld : L.length ≤ d := by simp [L]
  have fuel : a₀+L.length*dx ≤ b := by
    have mul := Nat.mul_le_mul (ld.trans dd) (show 2*d+1 ≤ 2*x+1 by omega)
    dsimp only [a₀,b,dx,conditionerExponent]; omega
  have fold := profile_fold L (fun U i => conditionAt B U (i+1)) (SlideState B) basicMV k dx b (x^(10^33))
    (fun i hi U v st room => by
      have it := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi))
      have uw := (Nat.le_add_left ..).trans (get U st (by omega))
      exact ⟨condition_step hx B h U st.1 (by omega) it ws uw,
        conditionAt_unit B h st.1 it,conditionAt_columns B h st.1 it st.2⟩) _ _ start fuel
  have ll := lll_at hx B h (power_one ws)
  have lw := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ll)
  have init := profile_empty basicMV k _ (lll_no_calls B) lw
  have len := ld.trans dd
  constructor
  · apply Profile.weaken (Profile.bind init (f := fun U => L.foldlM (fun S i => conditionAt B S (i+1)) U) fold.1) le_rfl
    cwork_fixed hx
  · rw [Nat.add_comm]
    exact get _ fold.2 fuel

end LinftySVP.Layered.Main.C5.WorkBits
