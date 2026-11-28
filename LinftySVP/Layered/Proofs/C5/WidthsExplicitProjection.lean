import LinftySVP.Layered.Proofs.C5.WidthsExplicit
import LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2

/-! A projection costs powers of the dimensions and is linear in the bits
of its input. All outer rounds use the denominator and radius of the same
original lattice. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing Preprocessing.ClosureB07Polynomial
open Impl.ReduceBasis SlideGramSize
open private matrix_entries_width rounds_reduced rounds_gs_bound from LinftySVP.Layered.Proofs.C5.Cost
open private ArithmeticProof.block_projection ArithmeticProof.leading ArithmeticProof.intervalCols
  from LinftySVP.Layered.Proofs.C5.Arithmetic

/-- Normalize the small binary lengths even when the matrix degree is a variable. -/
macro "c5_matrix_bound " h:term : tactic => `(tactic| (
  apply raise $h
  · c5_width_infer $h
  · clear * -; first | decide | omega | (simp only [max_self,show Nat.size 1 = 1 by decide,
        show Nat.size 2 = 2 by decide,
        show Nat.size 3 = 2 by decide,
        show Nat.size 4 = 3 by decide,
        show Nat.size 5 = 3 by decide,
        show Nat.size 6 = 3 by decide,
        show Nat.size 7 = 3 by decide,
        show Nat.size 8 = 4 by decide,
        show Nat.size 10 = 4 by decide,
        show Nat.size 11 = 4 by decide,
        show Nat.size 12 = 4 by decide,
        show Nat.size 13 = 4 by decide,
        show Nat.size 16 = 5 by decide,
        show Nat.size 32 = 6 by decide,
        show Nat.size 64 = 7 by decide,
        show Nat.size 1024 = 11 by decide]; omega)))

theorem common_width {m d w x k} (hx : 2 ≤ x) {B : Mat m d} (c : Common B w)
    (hm : m ≤ x) (hd : d ≤ x) (hw : w ≤ x^k) : width B ≤ x^(k+16) := by
  apply (matrix_entries_width hd B hm c.entry).trans
  c5_matrix_bound hx

theorem product_power {m d r x i j} (hx : 2 ≤ x) (A : Mat m d) (B : Mat d r)
    (hm : m ≤ x) (hd : d ≤ x) (hr : r ≤ x) (wa : width A ≤ x^i) (wb : width B ≤ x^j) :
    width (A*B) ≤ x^(max i j+24) := by
  have c := (Common.input A).mul (Common.input B)
  apply (common_width hx c hm hr (k := max i j+5) (by c5_matrix_bound hx)).trans
  apply Nat.pow_le_pow_right (by omega); omega

theorem block_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) (p r : ℕ) (inside : p+r ≤ d) :
    width (block B p r) ≤ x^(k+48) := by
  let F := ArithmeticProof.leading B p (by omega)
  let J := ArithmeticProof.intervalCols B p r inside
  have f : Common F (width B) := (Common.input B).select id (Fin.castLE (by omega))
  have s : Common J (width B) := (Common.input B).select id (fun t => ⟨p+t.val,by omega⟩)
  have mat := ((Common.one m).sub ((f.mul (f.transpose.mul f).inv).mul f.transpose)).mul s
  have hp : p ≤ x := by omega
  rw [ArithmeticProof.block_projection B rank p r inside]
  apply common_width (k := k+32) hx mat hm (by omega)
  unfold inverseWidth
  c5_matrix_bound hx

private theorem round_size_bound {x n s l : ℕ} (hx : 2 ≤ x) (hn : n ≤ x)
    (hs : s ≤ x^398) (hl : l ≤ x^4) :
    n+n+(2*l+n*n*(2*(6*s)+4*(s+1)+3))+1 ≤ x^414 := by c5_matrix_bound hx

/-- The unprocessed suffix can vary with the round. The common denominator
and the independent radius in this estimate both come from the input A. -/
theorem round_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (i : ℕ) (hi : i ≤ a.n) : width (rounds A i).out ≤ (scale a)^414 := by
  have hx := two a
  have hn := dimension a
  have wa := input_power h
  have sa : size A ≤ (scale a)^398 := by unfold width at wa; omega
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
              sizeReduced_column_bound B (rounds_reduced A valid hi)
                (mul_nonneg (by positivity) (lambdaN_nonneg A)) (rounds_gs_bound A valid hi) c
        _ ≤ (2:ℝ)^size A*(2^(a.n+1)*2^(3*size A)) := mul_le_mul n2
              (mul_le_mul_of_nonneg_left (lambdaN_le_two_pow_size A valid.1 valid.2) (by positivity))
              (mul_nonneg (by positivity) (lambdaN_nonneg A)) (by positivity)
        _ = (2:ℝ)^(size A+(a.n+1)+3*size A) := by simp only [pow_add,mul_assoc]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by have := valid.1; omega)
    have w := size_le_of_sameLattice_entry_bound A B (rounds_lattice A valid.2 _ hi) _ mag
    have header : (encNat a.n).length ≤ (scale a)^4 :=
      (Encoding.encNat_length_le_value _).trans (by c5_matrix_bound hx)
    change a.n+a.n+size B+1 ≤ _
    exact (Nat.add_le_add_right (Nat.add_le_add_left w (a.n+a.n)) 1).trans
      (round_size_bound hx hn sa header)

theorem round_rank {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (i : ℕ) (hi : i ≤ a.n) : FullColRank (rounds A i).out :=
  Matrix.linearIndependent_cols_of_det_ne_zero
    (det_ne_zero_of_sameLattice (rounds_lattice A h.1.1.2 i hi) h.1.1.2)

theorem projected_rank {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    FullColRank (Top.projectedBlock (rounds A j.val).out j) :=
  block_rank _ (round_rank h _ j.isLt.le) _ _ (by omega)

theorem projected_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (Top.projectedBlock (rounds A j.val).out j) ≤ (scale a)^462 :=
  block_power (two a) _ (round_rank h _ j.isLt.le) (dimension a) (dimension a)
    (round_power h _ j.isLt.le) _ _ (by omega)

theorem projected_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (Top.projectedBlock (rounds A j.val).out j) ≤ stdWidth a :=
  std (projected_power h j) (by decide)

end LinftySVP.Layered.Main.C5.Widths
