import LinftySVP.Layered.Impl.ReduceBasis.TopPublicPlan

/-! Explicit word widths at the round boundaries, against the frozen
standard width. The published `C5.round_widths` hides its constants behind an
existential; the same argument gives them explicitly. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Model C5 FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial FasterSVP.GDD26.A4Math
open private C5.rounds_reduced C5.rounds_gs_bound from LinftySVP.Layered.Proofs.C5.Cost

/-- `C5.round_widths` with its witnesses 40 and 4. -/
theorem round_widths_explicit {n} (A : RationalBasis n) (h : ValidInput A) :
    ∀ i ≤ n, C5.width (rounds A i).out ≤ 40*(C5.width A)^4 := by
  intro i hi
  let s := size A
  have ns : n ≤ s := Encoding.basis_dim_le_size A
  have sn : 1 ≤ s := h.1.trans ns
  have ws : s ≤ C5.width A := by unfold C5.width; dsimp [s]; omega
  have w4 : C5.width A ≤ (C5.width A)^4 := by
    simpa using (Nat.pow_le_pow_right (sn.trans ws) (by decide : 1 ≤ 4))
  cases i with
  | zero =>
    change C5.width A ≤ _
    omega
  | succ t =>
    let B := (rounds A (t+1)).out
    have same := rounds_lattice A h.2 _ hi
    have mag (r j : Fin n) : |(B r j:ℝ)| ≤ (2:ℝ)^(6*s^1) := by
      have aux : (n:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast ns.trans (Nat.lt_two_pow_self : s < 2^s).le
      calc
        _ ≤ FasterSVP.GDD26.norm (col B j) := by
          simpa only [col] using (abs_coord_le_infNorm (col B j) r).trans (infNorm_le_euclidean _)
        _ ≤ n*((2:ℝ)^(n+1)*lambdaN A) :=
          sizeReduced_column_bound B (C5.rounds_reduced A h hi) (mul_nonneg (by positivity) (lambdaN_nonneg A))
            (C5.rounds_gs_bound A h hi) j
        _ ≤ (2:ℝ)^s * (2^(n+1)*2^(3*s)) := mul_le_mul aux
            (mul_le_mul_of_nonneg_left (lambdaN_le_two_pow_size A h.1 h.2) (by positivity))
            (mul_nonneg (by positivity) (lambdaN_nonneg A)) (by positivity)
        _ = (2:ℝ)^(s+(n+1)+3*s) := by simp only [pow_add,mul_assoc]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simp; omega)
    have cost := size_polynomial_of_sameLattice_entry_bound A B h.1 same 6 1 mag
    have cs : s^4 ≤ (C5.width A)^4 := Nat.pow_le_pow_left ws 4
    change (n+n+size B+1) ≤ 40*(C5.width A)^4
    change size B ≤ 29*s^4 at cost
    omega

/-- A reachable request carries a gamma basis of polynomial packet width. -/
theorem reachable_width {a : Input} {A : RationalBasis a.n} (h : ReachableRequest a A) :
    C5.width A ≤ 2*a.n+2*(2*a.n+1)+a.n*a.n*(4*payloadBits a+3)+1 := by
  obtain ⟨⟨_,ell,he,g,hg,rfl⟩,_⟩ := h
  exact gamma_width a ell he g hg

private theorem payload_large (a : Input) : 16*(a.n+a.S+2)^4 ≤ payloadBits a := by
  have pw : (a.n+a.S+2)^4 ≤ (a.n+a.S+2)^256 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 16*(a.n+a.S+2)^4 ≤ 10^20*(a.n+a.S+2)^256 := Nat.mul_le_mul (by norm_num) pw
    _ ≤ _ := by (unfold payloadBits; exact Nat.le_add_left _ _)

/-- Every round-boundary basis of a reachable request, including the
input and the last pre-final basis, has total encoding within `stdWidth`. -/
theorem round_width_std {a : Input} {A : RationalBasis a.n} (h : ReachableRequest a A) :
    ∀ i ≤ a.n, C5.width (rounds A i).out ≤ stdWidth a := by
  intro i hi
  have r := round_widths_explicit A h.1.1 i hi
  have g := reachable_width h
  set N := a.n+a.S+2 with hN
  set P := payloadBits a with hP
  have hP16 : 16*N^4 ≤ P := payload_large a
  have N1 : 1 ≤ N := by omega
  have nN : a.n ≤ N := by omega
  have N4 : 1 ≤ N^4 := Nat.one_le_pow _ _ N1
  have P12 : 12 ≤ P := by omega
  have sq : a.n*a.n ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul nN nN
  have N2 : N ≤ N^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left N N1
  have W : C5.width A ≤ 5*N^2*P := by
    have t1 : a.n*a.n*(4*P+3) ≤ N^2*(4*P+3) := Nat.mul_le_mul_right _ sq
    have t2 : N^2*(4*P+3)+9*N^2 ≤ 5*N^2*P := by nlinarith
    omega
  have W4 : (C5.width A)^4 ≤ (5*N^2*P)^4 := Nat.pow_le_pow_left W 4
  have sqP : 256*N^8 ≤ P^2 := by
    have := Nat.mul_le_mul hP16 hP16
    calc 256*N^8 = (16*N^4)*(16*N^4) := by ring
      _ ≤ P*P := this
      _ = P^2 := by ring
  have core : 40*(5*N^2*P)^4 ≤ 100*P^6 := by
    have e1 : 40*(5*N^2*P)^4 = 25000*(N^8*P^4) := by ring
    have e2 : 100*P^6 = 100*(P^2*P^4) := by ring
    rw [e1,e2]
    have := Nat.mul_le_mul_right (P^4) sqP
    nlinarith
  have top : P^6 ≤ (a.n+a.S+P+2)^6 := Nat.pow_le_pow_left (by omega) 6
  have std : stdWidth a=100*(a.n+a.S+P+2)^6 := rfl
  rw [std]
  calc C5.width (rounds A i).out ≤ 40*(C5.width A)^4 := r
    _ ≤ 40*(5*N^2*P)^4 := Nat.mul_le_mul_left _ W4
    _ ≤ 100*P^6 := core
    _ ≤ _ := Nat.mul_le_mul_left _ top

/-- One entry's numerator and denominator are inside the matrix width. -/
theorem entry_bits_le_width {m d} (B : Mat m d) (i : Fin m) (j : Fin d) :
    (B i j).num.natAbs.size+(B i j).den.size ≤ C5.width B := by
  have one : (encRat (B i j)).length ≤ ∑ r : Fin m, ∑ c : Fin d, (encRat (B r c)).length := by
    have row : (encRat (B i j)).length ≤ ∑ c : Fin d, (encRat (B i c)).length :=
      Finset.single_le_sum (f := fun c => (encRat (B i c)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact row.trans (Finset.single_le_sum (f := fun r => ∑ c : Fin d, (encRat (B r c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have len := Encoding.encRat_length (B i j)
  have total := Encoding.size_eq_sum B
  unfold C5.width
  omega

/-- Word-level form used by copies and arithmetic on round-boundary bases. -/
theorem round_entry_bits {a : Input} {A : RationalBasis a.n} (h : ReachableRequest a A) {i : ℕ} (hi : i ≤ a.n)
    (r c : Fin a.n) :
    bits ((rounds A i).out r c).num ≤ stdWidth a ∧ bits (((rounds A i).out r c).den : ℤ) ≤ stdWidth a := by
  have e := entry_bits_le_width (rounds A i).out r c
  have w := round_width_std h i hi
  constructor
  · change ((rounds A i).out r c).num.natAbs.size ≤ _; omega
  · change ((((rounds A i).out r c).den : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_natCast]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
