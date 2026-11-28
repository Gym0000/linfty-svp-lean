import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Model C5 C5.Widths Preprocessing Preprocessing.ClosureB07Polynomial
open FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.rounds_reduced C5.rounds_gs_bound C5.SlideState C5.columnBound_mono from LinftySVP.Layered.Proofs.C5.Cost

private theorem rootPower (x : ℕ) (hx : 128 ≤ x) : (x+1)^256 ≤ x^257 := by
  have b : (x+1)^64 ≤ 2*x^64 := by
    apply Nat.le_of_mul_le_mul_left (c := 128^64) _ (by decide)
    calc
      _ = (128*(x+1))^64 := (mul_pow 128 (x+1) 64).symm
      _ ≤ (129*x)^64 := Nat.pow_le_pow_left (by omega) _
      _ = 129^64*x^64 := mul_pow 129 x 64
      _ ≤ (2*128^64)*x^64 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [Nat.mul_comm 2 (128^64),Nat.mul_assoc]
  calc
    (x+1)^256 = ((x+1)^64)^4 := pow_mul (x+1) 64 4 
    _ ≤ (2*x^64)^4 := Nat.pow_le_pow_left b _
    _ = 16*x^256 := by rw [mul_pow,←pow_mul]; rfl
    _ ≤ x*x^256 := Nat.mul_le_mul_right _ (by omega)
    _ = x^257 := (pow_succ' x 256).symm

private theorem payload_large_rank (a : Input) (big : 64≤a.n) : payloadBits a ≤ (scale a)^257 := by
  let x := scale a
  have sz : a.n ≤ a.S := Preprocessing.Encoding.basis_dim_le_size a.B
  have orig := original_scale a
  exact (Nat.lt_pow_nthRoot_add_one (by decide : 256 ≠ 0) (payloadBits a)).le.trans (rootPower x (by (dsimp [x]; omega)))

private theorem inputEstimate {x t : ℕ} (hx : 128≤x) (ht : 1≤t) :
    2*x+2*(2*x+1)+x*x*(4*t+3)+1 ≤ t*x^3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  ring_nf
  omega

private theorem roundEstimate {x t : ℕ} (hx : 128≤x) (ht : 1≤t) :
    x+x+(2*t+x*x*(2*(6*t)+4*(t+1)+3))+1 ≤ t*x^3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  ring_nf
  omega

private theorem shortRoundWidth {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (big : 64≤a.n) (i : ℕ) (hi : i ≤ a.n) : width (rounds A i).out ≤ (scale a)^263 := by
  have hx := two a
  have hn := dimension a
  have x128 : 128 ≤ scale a := by
    have orig := original_scale a
    have s : a.n ≤ a.S := Preprocessing.Encoding.basis_dim_le_size a.B
    omega
  have wt := payload_large_rank a big
  have wa : width A ≤ (scale a)^260 := (Top.reachable_width h).trans (by
    calc
      _ ≤ 2*(scale a)+2*(2*(scale a)+1)+(scale a)*(scale a)*(4*(scale a)^257+3)+1 := by gcongr
      _ ≤ (scale a)^257*(scale a)^3 := inputEstimate x128 (Nat.one_le_pow _ _ (by omega))
      _ = _ := (pow_add ..).symm)
  have sa : size A ≤ (scale a)^260 := by unfold C5.width at wa; omega
  cases i with
  | zero => exact raise hx wa (by decide)
  | succ t =>
    let B := (rounds A (t+1)).out
    have valid := h.1.1
    have dS := Encoding.basis_dim_le_size A
    have mag (r c : Fin a.n) : |(B r c : ℝ)| ≤ (2:ℝ)^(6*size A) := by
      have n2 : (a.n:ℝ) ≤ (2:ℝ)^size A := by
        exact_mod_cast dS.trans (Nat.lt_two_pow_self : size A < 2^size A).le
      calc _ ≤ FasterSVP.GDD26.norm (col B c) :=
              (abs_coord_le_infNorm (col B c) r).trans (infNorm_le_euclidean _)
        _ ≤ a.n*((2:ℝ)^(a.n+1)*lambdaN A) :=
              sizeReduced_column_bound B (C5.rounds_reduced A valid hi)
                (mul_nonneg (by positivity) (lambdaN_nonneg A)) (C5.rounds_gs_bound A valid hi) c
        _ ≤ (2:ℝ)^size A*(2^(a.n+1)*2^(3*size A)) := mul_le_mul n2
              (mul_le_mul_of_nonneg_left (lambdaN_le_two_pow_size A valid.1 valid.2) (by positivity))
              (mul_nonneg (by positivity) (lambdaN_nonneg A)) (by positivity)
        _ = (2:ℝ)^(size A+(a.n+1)+3*size A) := by simp only [pow_add,mul_assoc]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by have := valid.1; omega)
    have w := size_le_of_sameLattice_entry_bound A B (rounds_lattice A valid.2 _ hi) _ mag
    have header : (encNat a.n).length ≤ (scale a)^4 :=
      (Encoding.encNat_length_le_value _).trans (by c5_matrix_bound hx)
    change a.n+a.n+size B+1 ≤ _
    apply (Nat.add_le_add_right (Nat.add_le_add_left w (a.n+a.n)) 1).trans
    have header' := header.trans (Nat.pow_le_pow_right (by omega) (by decide : 4≤260))
    calc
      _ ≤ scale a+scale a+(2*(scale a)^260+(scale a)*(scale a)*(2*(6*(scale a)^260)+4*((scale a)^260+1)+3))+1 := by gcongr
      _ ≤ (scale a)^260*(scale a)^3 := roundEstimate x128 (Nat.one_le_pow _ _ (by omega))
      _ = _ := (pow_add ..).symm

theorem tourProjectedWidth {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64≤a.n-j.val) :
    width (Top.projectedBlock (rounds A j.val).out j) ≤ (scale a)^311 :=
  block_power (two a) _ (round_rank h _ j.isLt.le) (dimension a) (dimension a)
    (shortRoundWidth h (by omega) _ j.isLt.le) _ _ (by omega)

theorem tour_query_width {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64≤a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    ∀ q ∈ (slide (@exactMV) B k).calls, width q.basis ≤ (scale a)^467 := by
  intro B k q hit
  have rank := projected_rank reach j
  obtain ⟨hq,hk,_⟩ := block_range large
  exact record_width (two a) B rank (dimension a) ((Nat.sub_le ..).trans (dimension a))
    (tourProjectedWidth reach j large) (slide_records (@exactMV) B rank hq hk (mv_exact _) q hit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
