import LinftySVP.Layered.Proofs.C5.Cost
import Mathlib

/-! Explicit constants for the C5 cost bounds, part 1: a small toolkit that
turns a concrete polynomial into a closed-form bound, the explicit LLL work
bound and the explicit completion bound.

Every constant below is a closed expression over numerals, addition,
multiplication and exponentiation. The original file Cost.lean is untouched:
the explicit statements live here and are proved by replaying the
corresponding existential proofs with the witnesses computed by hand. -/

namespace LinftySVP.Layered.Main.C5

open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open scoped BigOperators

open private productSize inverseSize coordinateSize basisSize changesSize feePolynomial
  lllFuelBound lllArgument lllTotal lll_fuel_bound lll_loop_budget columnBound_mono fee_mono
  input_columns completion_entries ColumnBound primitiveTotal product_size_bound block_width
  reverse_dual_width return_width embed_width coefficient_width changed_widths
  vectorWidth coefficientExponent PrimitivePrice
  from LinftySVP.Layered.Proofs.C5.Cost
open private ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

/-! ### A toolkit: from a concrete polynomial to a closed-form bound -/

/-- The degree of a polynomial is a natural number below the bottom element. -/
private abbrev dB (k : ℕ) : WithBot ℕ := Nat.cast k

/-- Degrees add over a sum, with the weaker but always valid max bound. -/
private theorem deg_add {p q : Polynomial ℕ} {n : ℕ}
    (hp : (p.degree : WithBot ℕ) ≤ dB n)
    (hq : (q.degree : WithBot ℕ) ≤ dB n) :
    ((p + q).degree : WithBot ℕ) ≤ dB n :=
  (Polynomial.degree_add_le p q).trans (max_le hp hq)

/-- Degrees add over a sum, with the summands given explicitly. -/
private theorem deg_add' (p q : Polynomial ℕ) {n : ℕ}
    (hp : (p.degree : WithBot ℕ) ≤ dB n)
    (hq : (q.degree : WithBot ℕ) ≤ dB n) :
    ((p + q).degree : WithBot ℕ) ≤ dB n :=
  (Polynomial.degree_add_le p q).trans (max_le hp hq)

/-- Degrees multiply over a product. -/
private theorem deg_mul {p q : Polynomial ℕ} {n m : ℕ}
    (hp : (p.degree : WithBot ℕ) ≤ dB n)
    (hq : (q.degree : WithBot ℕ) ≤ dB m) :
    ((p * q).degree : WithBot ℕ) ≤ dB (n + m) := by
  rw [Polynomial.degree_mul]
  have h := add_le_add hp hq
  rwa [← Nat.cast_add] at h

/-- Degrees multiply over a power. -/
private theorem deg_pow {p : Polynomial ℕ} {n k : ℕ}
    (hp : (p.degree : WithBot ℕ) ≤ dB k) :
    ((p ^ n).degree : WithBot ℕ) ≤ dB (k * n) := by
  induction n with
  | zero =>
    have h1 : ((1 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 0 := by
      rw [show (1 : Polynomial ℕ) = Polynomial.C 1 from rfl, Polynomial.degree_C (by norm_num)]
      exact Nat.cast_le.mpr (Nat.zero_le 0)
    simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have h := deg_mul ih hp
    rw [(Nat.mul_succ k n).symm] at h
    exact h

/-- The variable has degree one. -/
private theorem deg_X : ((Polynomial.X : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 := by
  rw [Polynomial.degree_X]
  exact Nat.cast_le.mpr (Nat.le_refl 1)

/-- Monotonicity of the degree bound, for a numerically known bound. -/
private theorem deg_le {p : Polynomial ℕ} {n m : ℕ}
    (h : (p.degree : WithBot ℕ) ≤ dB n) (hn : n ≤ m) :
    (p.degree : WithBot ℕ) ≤ dB m :=
  h.trans (Nat.cast_le.mpr hn)

/-- A numeral polynomial of degree zero, raised to any bound. -/
private theorem deg_c (n m : ℕ) (hm : 0 < n) :
    ((n : Polynomial ℕ).degree : WithBot ℕ) ≤ dB m := by
  rw [show (n : Polynomial ℕ) = Polynomial.C n from rfl]
  rw [Polynomial.degree_C (by omega)]
  exact Nat.cast_le.mpr (Nat.zero_le m)

/-! ### The growth bound -/

/-- For a concrete polynomial, the value at a positive argument is bounded by
the sum of its coefficients times a power of the argument. -/
private theorem poly_eval_le (p : Polynomial ℕ) (x k : ℕ)
    (hk : (p.degree : WithBot ℕ) ≤ dB k) (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ k := by
  have key : ∀ n ∈ p.support, n ≤ k := by
    intro n hn
    by_contra hnk
    have hlt : (p.degree : WithBot ℕ) < (n : WithBot ℕ) := by
      refine lt_of_le_of_lt hk ?_
      exact_mod_cast (by omega : k < n)
    exact (Polynomial.mem_support_iff.mp hn) (Polynomial.coeff_eq_zero_of_degree_lt hlt)
  have hone : (∑ n ∈ p.support, p.coeff n) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one]
  have hsum : p.eval x = ∑ n ∈ p.support, p.coeff n * x ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    p.eval x = ∑ n ∈ p.support, p.coeff n * x ^ n := hsum
    _ ≤ ∑ n ∈ p.support, p.coeff n * x ^ k := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (key n hn)) (Nat.zero_le (p.coeff n))
    _ = (∑ n ∈ p.support, p.coeff n) * x ^ k := by rw [Finset.sum_mul]
    _ = p.eval 1 * x ^ k := by rw [hone]

/-! ### Degrees of the size helpers -/

/-- The size helper productSize s a b has degree at most 3 + A + B. -/
private theorem deg_prodSize {s a b : Polynomial ℕ} {A B : ℕ}
    (hs : (s.degree : WithBot ℕ) ≤ dB 1)
    (ha : (a.degree : WithBot ℕ) ≤ dB A)
    (hb : (b.degree : WithBot ℕ) ≤ dB B) :
    (productSize s a b).degree ≤ dB (3 + A + B) := by
  have h2s : ((2*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) hs
  have h2si : ((2*s+1 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_add (n := 1) h2s (deg_c 1 1 (by norm_num))
  have hs2 : ((s*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 2 :=
    deg_mul (n := 1) (m := 1) hs hs
  have hab : ((a+b : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (A + B) :=
    deg_add (n := A + B) (deg_le ha (by omega)) (deg_le hb (by omega))
  have h6ab : ((6*(a+b) : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (A + B) :=
    deg_le (deg_mul (n := 0) (m := A + B) (deg_c 6 0 (by norm_num)) hab) (by omega)
  have hinner : ((2*s+6*(a+b)+11 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (1 + A + B) := by
    refine deg_add (n := 1 + A + B) ?_ (deg_c 11 (1 + A + B) (by norm_num))
    refine deg_add (n := 1 + A + B) ?_ ?_
    · exact deg_le h2s (by omega)
    · exact deg_le h6ab (by omega)
  have hprod : ((s*s*(2*s+6*(a+b)+11) : Polynomial ℕ).degree : WithBot ℕ) ≤
      dB (3 + A + B) :=
    deg_le (deg_mul (n := 2) (m := 1 + A + B) (deg_le hs2 (by omega))
      (deg_le hinner (by omega))) (by omega)
  unfold productSize
  refine deg_add (n := 3 + A + B) ?_ ?_
  · exact deg_le (deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) h2si) (by omega)
  · exact deg_le hprod (by omega)

/-- The size helper inverseSize s a has degree at most 4 + A. -/
private theorem deg_invSize {s a : Polynomial ℕ} {A : ℕ}
    (hs : (s.degree : WithBot ℕ) ≤ dB 1)
    (ha : (a.degree : WithBot ℕ) ≤ dB A) :
    (inverseSize s a).degree ≤ dB (4 + A) := by
  have h2s : ((2*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) hs
  have h2si : ((2*s+1 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_add (n := 1) h2s (deg_c 1 1 (by norm_num))
  have hs2 : ((s*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 2 :=
    deg_mul (n := 1) (m := 1) hs hs
  have hssa : ((s*s+s*a : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (2 + A) :=
    deg_add (n := 2 + A) (deg_le hs2 (by omega))
      (deg_le (deg_mul (n := 1) (m := A) hs ha) (by omega))
  have h4 : ((4*(s*s+s*a) : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (2 + A) :=
    deg_le (deg_mul (n := 0) (m := 2 + A) (deg_c 4 0 (by norm_num)) hssa) (by omega)
  have hsa1 : ((s*(a+1) : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (1 + A) :=
    deg_le (deg_mul (n := 1) (m := A) hs
      (deg_add (n := A) ha (deg_c 1 A (by norm_num)))) (by omega)
  have h8 : ((8*(s*(a+1)+1) : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (1 + A) :=
    deg_le (deg_mul (n := 0) (m := 1 + A) (deg_c 8 0 (by norm_num))
      (deg_add (n := 1 + A) (deg_le hsa1 (by omega)) (deg_c 1 (1 + A) (by norm_num)))) (by omega)
  have hinner : ((4*(s*s+s*a)+8*(s*(a+1)+1)+6 : Polynomial ℕ).degree : WithBot ℕ) ≤
      dB (2 + A) := by
    refine deg_add (n := 2 + A) ?_ (deg_c 6 (2 + A) (by norm_num))
    refine deg_add (n := 2 + A) ?_ ?_
    · exact deg_le h4 (by omega)
    · exact deg_le h8 (by omega)
  have hprod : ((s*s*(4*(s*s+s*a)+8*(s*(a+1)+1)+6) : Polynomial ℕ).degree : WithBot ℕ) ≤
      dB (4 + A) :=
    deg_le (deg_mul (n := 2) (m := 2 + A) (deg_le hs2 (by omega))
      (deg_le hinner (by omega))) (by omega)
  unfold inverseSize
  refine deg_add (n := 4 + A) ?_ ?_
  · exact deg_le (deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) h2si) (by omega)
  · exact deg_le hprod (by omega)

/-- The size helper coordinateSize s has degree at most 16. -/
private theorem deg_coordSize {s : Polynomial ℕ} (hs : (s.degree : WithBot ℕ) ≤ dB 1) :
    (coordinateSize s).degree ≤ dB 16 := by
  have h1 : (productSize s s s).degree ≤ dB 5 :=
    deg_le (deg_prodSize (A := 1) (B := 1) hs (deg_le hs (by omega)) (deg_le hs (by omega)))
      (by omega)
  have h2 : (inverseSize s (productSize s s s)).degree ≤ dB 9 := by
    refine deg_le (deg_invSize (A := 5) hs ?_) (by omega)
    omega
  have h3 : (productSize s (inverseSize s (productSize s s s)) s).degree ≤ dB 13 :=
    deg_le (deg_prodSize (A := 9) (B := 1) hs (deg_le h2 (by omega)) (deg_le hs (by omega)))
      (by omega)
  unfold coordinateSize
  exact deg_le h3 (by omega)

/-- The size helper basisSize s b has degree at most 3 + B. -/
private theorem deg_basisSize {s b : Polynomial ℕ} {B : ℕ}
    (hs : (s.degree : WithBot ℕ) ≤ dB 1)
    (hb : (b.degree : WithBot ℕ) ≤ dB B) :
    (basisSize s b).degree ≤ dB (3 + B) := by
  have h2s : ((2*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) hs
  have h2si : ((2*s+1 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_add (n := 1) h2s (deg_c 1 1 (by norm_num))
  have hs2 : ((s*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 2 :=
    deg_mul (n := 1) (m := 1) hs hs
  have hinner : ((2*b+4*(s+1)+3 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (1 + B) := by
    refine deg_add (n := 1 + B) ?_ (deg_c 3 (1 + B) (by norm_num))
    refine deg_add (n := 1 + B) ?_ ?_
    · exact deg_le (deg_mul (n := 0) (m := B) (deg_c 2 0 (by norm_num)) hb) (by omega)
    · exact deg_le (deg_mul (n := 0) (m := 1) (deg_c 4 0 (by norm_num))
        (deg_add (n := 1) hs (deg_c 1 1 (by norm_num)))) (by omega)
  have hprod : ((s*s*(2*b+4*(s+1)+3) : Polynomial ℕ).degree : WithBot ℕ) ≤ dB (3 + B) :=
    deg_le (deg_mul (n := 2) (m := 1 + B) (deg_le hs2 (by omega)) (deg_le hinner (by omega)))
      (by omega)
  unfold basisSize
  refine deg_add (n := 3 + B) ?_ ?_
  · exact deg_le (deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) h2si) (by omega)
  · exact deg_le hprod (by omega)

/-- The size helper changesSize s b has degree at most 20 + B. -/
private theorem deg_changesSize {s b : Polynomial ℕ} {B : ℕ}
    (hs : (s.degree : WithBot ℕ) ≤ dB 1)
    (hb : (b.degree : WithBot ℕ) ≤ dB B) :
    (changesSize s b).degree ≤ dB (23 + B) := by
  have hb1 : (basisSize s b).degree ≤ dB (3 + B) :=
    deg_basisSize (B := B) hs (deg_le hb (by omega))
  have hp : (productSize s (coordinateSize s) (basisSize s b)).degree ≤
      dB (22 + B) :=
    deg_le (deg_prodSize (A := 16) (B := 3 + B) hs (deg_le (deg_coordSize hs) (by omega))
      (deg_le hb1 (by omega))) (by omega)
  have h2s : ((2*s : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) hs
  unfold changesSize
  refine deg_add (n := 23 + B) ?_ ?_
  · refine deg_add (n := 23 + B) ?_ ?_
    · exact deg_le (deg_add (n := 1) h2s (deg_c 1 1 (by norm_num))) (by omega)
    · exact deg_le hb1 (by omega)
  · refine deg_add (n := 23 + B) ?_ ?_
    · exact deg_le (deg_add (n := 1) h2s (deg_c 1 1 (by norm_num))) (by omega)
    · exact deg_le hp (by omega)

/-- The fee helper feePolynomial q has degree at most 8 * A. -/
private theorem deg_fee {q : Polynomial ℕ} {A : ℕ}
    (hq : (q.degree : WithBot ℕ) ≤ dB A) :
    (feePolynomial q).degree ≤ dB (8 * A) := by
  unfold feePolynomial
  refine deg_le (deg_mul (n := 0) (m := 8 * A) (deg_c 64 0 (by norm_num)) ?_) (by omega)
  refine deg_le (deg_pow (n := 8) (k := A)
    (deg_add (n := A) hq (deg_c 2 A (by norm_num)))) (by omega)

/-! ### The explicit LLL work bound -/

/-- The LLL size polynomial has degree at most 224. -/
private theorem deg_lllTotal : ((lllTotal (Polynomial.X : Polynomial ℕ)).degree : WithBot ℕ) ≤
    dB 224 := by
  unfold lllTotal
  set f : Polynomial ℕ := lllFuelBound (Polynomial.X : Polynomial ℕ) with hf_eq
  set b : Polynomial ℕ := 2*Polynomial.X + f*(Polynomial.X+1) with hb_eq
  set arg : Polynomial ℕ := lllArgument (Polynomial.X : Polynomial ℕ) b with harg_eq
  have hf : f.degree ≤ dB 3 := by
    rw [hf_eq]
    unfold lllFuelBound
    refine deg_mul (n := 0) (m := 3) (deg_c 4 0 (by norm_num)) ?_
    refine deg_add (n := 3) ?_ (deg_c 2 3 (by norm_num))
    exact deg_le (deg_mul (n := 2) (m := 1)
      (deg_mul (n := 1) (m := 1)
        (deg_mul (n := 0) (m := 1) (deg_c 6 0 (by norm_num)) deg_X) deg_X) deg_X) (by omega)
  have hXf : ((Polynomial.X + f : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 3 :=
    deg_add (n := 3) (deg_le deg_X (by omega)) (deg_le hf (by omega))
  have hfee1 : (feePolynomial (Polynomial.X + f)).degree ≤ dB 24 :=
    deg_le (deg_fee (A := 3) hXf) (by omega)
  have hX1 : ((Polynomial.X + 1 : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 1 :=
    deg_add (n := 1) deg_X (deg_c 1 1 (by norm_num))
  have hb' : b.degree ≤ dB 4 := by
    rw [hb_eq]
    refine deg_add (n := 4) ?_ ?_
    · exact deg_le (deg_mul (n := 0) (m := 1) (deg_c 2 0 (by norm_num)) deg_X) (by omega)
    · exact deg_le (deg_mul (n := 3) (m := 1) hf hX1) (by omega)
  have hcs : (changesSize (Polynomial.X : Polynomial ℕ) b).degree ≤ dB 27 :=
    deg_le (deg_changesSize (B := 4) (deg_le deg_X (by omega)) (deg_le hb' (by omega))) (by omega)
  have harg : arg.degree ≤ dB 27 := by
    rw [harg_eq]
    unfold lllArgument
    refine deg_add (n := 27) (deg_le deg_X (by omega)) ?_
    exact deg_le (deg_mul (n := 0) (m := 27) (deg_c 3 0 (by norm_num)) hcs) (by omega)
  have hfee2 : (feePolynomial arg).degree ≤ dB 216 :=
    deg_le (deg_fee (A := 27) harg) (by omega)
  have hfp : (f * feePolynomial arg).degree ≤ dB 219 :=
    deg_le (deg_mul (n := 3) (m := 216) (deg_le hf (by omega)) (deg_le hfee2 (by omega)))
      (by omega)
  have hsum3 : ((Polynomial.X + f + arg : Polynomial ℕ).degree : WithBot ℕ) ≤ dB 27 := by
    refine deg_add (n := 27) ?_ ?_
    · exact deg_le (deg_add (n := 27) (deg_le deg_X (by omega)) (deg_le hf (by omega))) (by omega)
    · exact deg_le harg (by omega)
  refine deg_add' (p := ((feePolynomial (Polynomial.X + f) + f * feePolynomial arg) + 1) +
      (Polynomial.X + f + arg)) (q := changesSize (Polynomial.X : Polynomial ℕ) b) (n := 224) ?_ ?_
  · refine deg_add' (p := (feePolynomial (Polynomial.X + f) + f * feePolynomial arg) + 1)
      (q := Polynomial.X + f + arg) (n := 224) ?_ ?_
    · refine deg_add' (p := feePolynomial (Polynomial.X + f) + f * feePolynomial arg)
        (q := 1) (n := 224) ?_ ?_
      · refine deg_add' (p := feePolynomial (Polynomial.X + f)) (q := f * feePolynomial arg)
          (n := 224) ?_ ?_
        · exact deg_le hfee1 (by omega)
        · exact deg_le hfp (by omega)
      · exact deg_c 1 224 (by norm_num)
    · exact deg_le hsum3 (by omega)
  · exact deg_le hcs (by omega)

/-- The LLL size polynomial at the argument one, computed. -/
private theorem lllTotal_one :
    (lllTotal (Polynomial.X : Polynomial ℕ)).eval 1 = 51216629475208522332170872770886202304171 := by
  simp only [lllTotal, lllFuelBound, lllArgument, changesSize, basisSize, productSize,
    coordinateSize, inverseSize, feePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- The LLL size polynomial at a positive argument, evaluated. -/
private theorem lllTotal_eval (s : ℕ) :
    (lllTotal (Polynomial.X : Polynomial ℕ)).eval s = lllTotal s := by
  simp only [lllTotal, lllFuelBound, lllArgument, changesSize, basisSize, productSize,
    coordinateSize, inverseSize, feePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]

/-- LLL82 Prop. 1.26 and section 1, with an explicit constant: the work, peak
and output widths of the LLL loop are bounded by a closed expression in the
input width. -/
theorem lll_bits_work_explicit : ∀ {m d} (B : Mat m d), FullColRank B →
    (lll B).work + (lll B).peak + width (intMatrixRat (lll B).out) +
      width (applyChange B (lll B).out) ≤
      51216629475208522332170872770886202304171 * (width B)^224 := by
  intro m d B h
  let s := width B
  let p := (lllPotential (denominator B) B).num.natAbs.size
  let n := lllFuelBound s
  let b := 2*s+n*(s+1)
  let arg := lllArgument s b
  let f := 4*(p+1)
  have sp : 1 ≤ s := by dsimp [s,width]; omega
  have fn : f ≤ n := lll_fuel_bound B h
  have pn : p ≤ n := by dsimp [f] at fn; omega
  have dim : d ≤ s := by dsimp [s,width]; omega
  have room : 2*s+f*(d+1) ≤ b := Nat.add_le_add_left (Nat.mul_le_mul fn (by omega)) _
  have start : ColumnBound (applyChange B 1) (2*s) := by
    rw [ArithmeticProof.initial_basis]; exact input_columns B s le_rfl
  obtain ⟨calls,ops,peak,out⟩ := lll_loop_budget B h s b le_rfl f _ 1 (by simp) start room
  let r := lllLoop B f 1
  change r.calls = [] at calls
  change r.localOps ≤ f*arithmeticFee arg+1 at ops
  change r.peak ≤ arg at peak
  change width (applyChange B r.out)+width (intMatrixRat r.out) ≤ changesSize s b at out
  have cost := Nat.mul_le_mul_right (arithmeticFee arg) fn
  have fee := fee_mono (Nat.add_le_add_left pn s)
  have e : lllTotal s ≤ 51216629475208522332170872770886202304171 * s^224 := by
    have h := poly_eval_le (lllTotal (Polynomial.X : Polynomial ℕ)) s 224 deg_lllTotal sp
    rw [lllTotal_eval, lllTotal_one] at h
    exact h
  apply le_trans _ e
  change arithmeticFee (s+p)+r.localOps+(([]++r.calls).map Query.ops).sum+max (s+p) r.peak+
    width (intMatrixRat r.out)+width (applyChange B r.out) ≤
    arithmeticFee (s+n)+n*arithmeticFee arg+1+(s+n+arg)+changesSize s b
  rw [calls]
  simp only [List.append_nil,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

/-- GDD26 App. A.4, signed iterative extended gcd, with an explicit constant:
the bound concerns the actual product of the two-column Bezout updates. -/
theorem completion_bits_explicit : ∀ {d} (z : Coeff d), z ≠ 0 →
    width (intMatrixRat (completion z)) ≤ 40 * (d + zwidth z)^4 := by
  intro d z nz
  have hd : 0 < d := by
    by_contra! h
    apply nz
    funext i
    exact False.elim (by have := i.isLt; omega)
  let s := d+zwidth z
  have ds : d ≤ s := Nat.le_add_right ..
  have sp : 1 ≤ s := by omega
  have limb (j : Fin d) : (z j).natAbs ≤ 2^s := by
    have e := Finset.single_le_sum (s := Finset.univ) (f := fun i => (z i).natAbs.size+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    apply (Nat.size_le.mp _).le
    dsimp [s,zwidth]
    omega
  have mag (i j : Fin d) : (completion z i j).natAbs ≤ 2^((s+1)*d) := by
    simpa only [pow_mul,pow_succ',mul_comm 2 (2^s)] using
      completion_entries z hd (Nat.one_le_two_pow) limb i j
  have word (i j : Fin d) : (encRat (intMatrixRat (completion z) i j)).length ≤
      2*((s+1)*d+2)+3 := by
    have e : (completion z i j).natAbs.size ≤ (s+1)*d+1 := Nat.size_le.mpr
      ((mag i j).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    change (encRat ((completion z i j : ℤ) : ℚ)).length ≤ _
    simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast]
    change 2 * ((completion z i j).natAbs.size+1)+3 ≤ _
    omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => word i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  have len := Encoding.encNat_length_le_value d
  unfold width
  rw [Encoding.size_eq_sum]
  change _ ≤ 40*s^4
  have p : 1 ≤ s^2 := Nat.one_le_pow _ _ sp
  have q : s ≤ s^2 := by nlinarith
  have le : d*(d*(2*((s+1)*d+2)+3)) ≤ s*(s*(2*((s+1)*s+2)+3)) := by gcongr
  nlinarith [total.trans le, Nat.mul_le_mul q p, Nat.mul_le_mul q q,
    Nat.mul_le_mul q (le_refl (s^2))]

/-! ### The explicit primitive price -/

/-- The primitive price polynomial, with explicit constants: one polynomial
bounds the primitive operations of the price structure at every size. -/
theorem primitive_price_explicit : ∀ s, PrimitivePrice s
    (Polynomial.eval s (primitiveTotal (Polynomial.C 51216629475208522332170872770886202304171)
      (Polynomial.C 40) 224 4 (Polynomial.X : Polynomial ℕ))) := by
  intro s
  simp only [primitiveTotal,feePolynomial,productSize,coordinateSize,inverseSize,vectorWidth,
    coefficientExponent,changesSize,basisSize,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one,
    Polynomial.eval_X]
  change PrimitivePrice s (primitiveTotal 51216629475208522332170872770886202304171 40 224 4 s)
  constructor
  · dsimp only [primitiveTotal]; omega
  · dsimp only [primitiveTotal,feePolynomial,arithmeticFee]; omega
  · intro m d r A B ha hb
    have hm : m ≤ s := by dsimp [width] at ha; omega
    have hd : d ≤ s := by dsimp [width] at ha; omega
    have hr : r ≤ s := by dsimp [width] at hb; omega
    have b := product_size_bound A B hm hd hr (by dsimp [width] at ha; omega : size A ≤ s)
      (by dsimp [width] at hb; omega : size B ≤ s)
    dsimp only [width,primitiveTotal]; omega
  · intro d z hd hz nz
    have b := (completion_bits_explicit z nz).trans
      (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (show d+zwidth z ≤ 2*s by omega) 4))
    dsimp only [primitiveTotal]; omega
  · intro m d B hs full
    have b := (lll_bits_work_explicit B full).trans
      (Nat.mul_le_mul_left 51216629475208522332170872770886202304171 (Nat.pow_le_pow_left hs 224))
    dsimp only [primitiveTotal]; omega
  · intro m d B p r h ws inside
    have b := block_width B h ws p r inside
    dsimp only [primitiveTotal]; omega
  · intro m d B h ws
    have b := reverse_dual_width B h ws
    dsimp only [primitiveTotal]; omega
  · intro d U hu ws
    have b := return_width U hu ws
    dsimp only [primitiveTotal]; omega
  · intro d r p U ds hs
    have b := embed_width p U ds hs
    dsimp only [primitiveTotal]; omega
  · intro m d B z h ws mag
    have b := coefficient_width B h ws z mag
    dsimp only [primitiveTotal]; omega
  · intro m d B U h ws mag
    have b := changed_widths B h U ws mag
    dsimp only [primitiveTotal]; omega

end LinftySVP.Layered.Main.C5
