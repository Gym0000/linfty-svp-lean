import Mathlib

/-! ## Modelling notes
We identify Λ with `Fin n → ℤ` using a lattice basis. Reduction and kernels are
coordinate models of Equation (4). Nonnegative weights take values in `ENNReal`;
this allows arbitrary (even infinite) mass. The forced mass is the mass on
pΛ minus the origin, and the remaining mass is the mass outside pΛ, avoiding
subtraction of infinite quantities. Thus the paper's `ρᵣ(pΛ) − 1` is represented
by mass on `pΛ \ {0}` (Gaussian weight at zero is 1), and
`ρᵣ(Λ) − ρᵣ(pΛ)` by mass on `Λ \ pΛ`. The expectation is the finite sum over
nonzero functionals divided by their cardinality; we assume `1 ≤ n` so this
set is nonempty. Inclusion symbols in the paper are interpreted as non-strict.

For Part C we use the specification's purely algebraic alternative: the index
relations for `pΛ ≤ M ≤ Λ`. No Euclidean dual lattice or covolume assertion is
made. Paper statements below retain the original mathematical notation, with
superscripts and fractions typeset inline.
-/

namespace GFH26a
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n p : ℕ} [Fact p.Prime]
abbrev V (n p : ℕ) := Fin n → ZMod p
abbrev Dual (n p : ℕ) := Module.Dual (ZMod p) (V n p)

local instance : Fintype (Dual n p) :=
  Fintype.ofInjective (fun φ : Dual n p => (φ : V n p → ZMod p)) DFunLike.coe_injective

def red : (Fin n → ℤ) →+ V n p where
  toFun x i := (x i : ZMod p)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def M (φ : Dual n p) : AddSubgroup (Fin n → ℤ) :=
  (φ.toAddMonoidHom.comp red).ker

def pL : AddSubgroup (Fin n → ℤ) := (red (n := n) (p := p)).ker

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary fact for counting functionals: the dual has pⁿ elements. -/
private theorem card_dual : Fintype.card (Dual n p) = p ^ n := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), Subspace.dual_finrank_eq]
  simp [V]

def nonzeroFunctionals (n p : ℕ) [Fact p.Prime] : Finset (Dual n p) :=
  Finset.univ.erase 0

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

The proof states: “There are pⁿ − 1 nonzero functionals on V.” -/
theorem card_nonzeroFunctionals : (nonzeroFunctionals n p).card = p ^ n - 1 := by
  simp [nonzeroFunctionals, card_dual]

private def ev (v : V n p) : Dual n p →ₗ[ZMod p] ZMod p :=
  Module.Dual.eval (ZMod p) (V n p) v

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary fact: evaluation at a nonzero vector is surjective. -/
private theorem ev_surjective {v : V n p} (hv : v ≠ 0) : Function.Surjective (ev v) := by
  apply surjective_of_nonzero_of_finrank_eq_one (K := ZMod p) (by simp)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hv
  intro h
  apply hφ
  change ev v φ = 0
  rw [h]
  rfl

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary fact: pⁿ⁻¹ functionals vanish at a nonzero vector, including zero. -/
private theorem card_ev_ker (hn : 1 ≤ n) {v : V n p} (hv : v ≠ 0) :
    Nat.card (ev v).toAddMonoidHom.ker = p ^ (n - 1) := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (ev v).toAddMonoidHom) (ev_surjective hv)
  have hc : Nat.card (Dual n p) = p ^ n := by
    rw [Nat.card_eq_fintype_card, card_dual]
  rw [hc] at h
  have he : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  simp only [Nat.card_eq_fintype_card, ZMod.card] at h
  rw [he] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos h

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Counting the nonzero functionals vanishing at a fixed nonzero residue. -/
theorem card_nonzero_vanishing (hn : 1 ≤ n) {v : V n p} (hv : v ≠ 0) :
    ((nonzeroFunctionals n p).filter (fun φ => φ v = 0)).card = p ^ (n - 1) - 1 := by
  have he : (nonzeroFunctionals n p).filter (fun φ => φ v = 0) =
      (Finset.univ.filter (fun φ : Dual n p => φ v = 0)).erase 0 := by
    ext φ
    simp [nonzeroFunctionals, and_comm]
  rw [he, Finset.card_erase_of_mem (by simp)]
  congr 1
  rw [← card_ev_ker hn hv, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

/-- Nonzero mass of a coordinate subgroup; equivalent to summing over its
nonzero elements. -/
def mass (f : (Fin n → ℤ) → ℝ≥0∞) (H : AddSubgroup (Fin n → ℤ)) : ℝ≥0∞ :=
  ∑' x, if x ∈ H ∧ x ≠ 0 then f x else 0

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary identity expressing the finite sum over nonzero functionals as a tsum. -/
private theorem sum_nonzero (g : Dual n p → ℝ≥0∞) :
    ∑ φ ∈ nonzeroFunctionals n p, g φ =
      ∑' φ : Dual n p, if φ ≠ 0 then g φ else 0 := by
  rw [tsum_fintype, ← Finset.sum_filter]
  congr 1
  ext φ
  simp [nonzeroFunctionals]

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary weighted version of the vanishing-functional count. -/
private theorem sum_vanishing_weight (hn : 1 ≤ n) {v : V n p} (hv : v ≠ 0)
    (a : ℝ≥0∞) :
    (∑' φ : Dual n p, if φ ≠ 0 ∧ φ v = 0 then a else 0) =
      (p ^ (n - 1) - 1 : ℕ) * a := by
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have he : Finset.univ.filter (fun φ : Dual n p => φ ≠ 0 ∧ φ v = 0) =
      (nonzeroFunctionals n p).filter (fun φ => φ v = 0) := by
    ext φ
    simp [nonzeroFunctionals, and_comm]
  rw [he, card_nonzero_vanishing hn hv]

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

Auxiliary pointwise identity separating forced and nonforced vectors. -/
private theorem sum_kernel_weight (hn : 1 ≤ n) (f : (Fin n → ℤ) → ℝ≥0∞)
    (x : Fin n → ℤ) :
    (∑' φ : Dual n p, if φ ≠ 0 then
      (if x ∈ M φ ∧ x ≠ 0 then f x else 0) else 0) =
    (p ^ n - 1 : ℕ) * (if x ∈ pL (p := p) ∧ x ≠ 0 then f x else 0) +
    (p ^ (n - 1) - 1 : ℕ) * (if x ∉ pL (p := p) then f x else 0) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hr : red (p := p) x = 0
  · have hm : ∀ φ : Dual n p, x ∈ M φ := by
      intro φ
      change φ (red x) = 0
      simp [hr]
    have hpL : x ∈ pL (p := p) := hr
    simp only [hm, hpL, not_true_eq_false, ite_false, mul_zero, add_zero]
    rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have he : Finset.univ.filter (fun φ : Dual n p => φ ≠ 0) =
        nonzeroFunctionals n p := by
      ext φ
      simp [nonzeroFunctionals]
    rw [he, card_nonzeroFunctionals]
  · have hpL : x ∉ pL (p := p) := hr
    simp only [hpL, false_and, ite_false, mul_zero, not_false_eq_true, ite_true, zero_add]
    have he : (fun φ : Dual n p => if φ ≠ 0 then
        (if x ∈ M φ ∧ x ≠ 0 then f x else 0) else 0) =
        (fun φ => if φ ≠ 0 ∧ φ (red x) = 0 then f x else 0) := by
      funext φ
      have hmem : x ∈ M φ ↔ φ (red x) = 0 := Iff.rfl
      simp only [hmem]
      split_ifs <;> simp_all
    rw [he, sum_vanishing_weight hn hr]

/-- Lemma 3.2 (Expected mass of a random kernel). For every r > 0,

`Eφ [ρr (M \ {0})] = ρr (pΛ) − 1 + (pⁿ⁻¹ − 1)/(pⁿ − 1) (ρr (Λ) − ρr (pΛ)).`

This is the arbitrary nonnegative-weight version, including infinite mass. -/
theorem expected_mass (hn : 1 ≤ n) (f : (Fin n → ℤ) → ℝ≥0∞) :
    (1 / (p ^ n - 1 : ℕ) : ℝ≥0∞) *
        (∑ φ ∈ nonzeroFunctionals n p, mass f (M φ)) =
      mass f (pL (p := p)) +
        ((p ^ (n - 1) - 1 : ℕ) / (p ^ n - 1 : ℕ) : ℝ≥0∞) *
          (∑' x : Fin n → ℤ, if x ∉ pL (p := p) then f x else 0) := by
  have hpos : 0 < p ^ n - 1 := by
    have hp := (Fact.out : p.Prime).two_le
    have : 1 < p ^ n := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hnz : ((p ^ n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  rw [sum_nonzero]
  simp only [mass]
  have he : (∑' φ : Dual n p, if φ ≠ 0 then
      ∑' x : Fin n → ℤ, (if x ∈ M φ ∧ x ≠ 0 then f x else 0) else 0) =
      ∑' x : Fin n → ℤ, ∑' φ : Dual n p, if φ ≠ 0 then
        (if x ∈ M φ ∧ x ≠ 0 then f x else 0) else 0 := by
    rw [← ENNReal.tsum_comm]
    congr 1
    funext φ
    by_cases hφ : φ = 0 <;> simp [hφ]
  rw [he]
  simp_rw [sum_kernel_weight hn f]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rw [one_div, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hnz (by simp), one_mul]
  congr 1
  rw [div_eq_mul_inv, mul_comm _ ((p ^ n - 1 : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]

/-- Lemma 3.1 (Index and determinant). The construction in Equation (4) satisﬁes

`pΛ ⊂ M ⊂ Λ, [Λ : M] = p,`

and

`L ⊂ Γ, [Γ : L] = p, det Γ = det L / p.`

Identification of the coordinate model of pΛ with the p-multiples. -/
theorem mem_pL_iff (x : Fin n → ℤ) :
    x ∈ pL (p := p) ↔ ∃ y : Fin n → ℤ, p • y = x := by
  change red x = 0 ↔ _
  constructor
  · intro hx
    have hd : ∀ i, (p : ℤ) ∣ x i := by
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) p).mp
      exact congrFun hx i
    choose y hy using hd
    refine ⟨y, ?_⟩
    ext i
    simpa [nsmul_eq_mul] using (hy i).symm
  · rintro ⟨y, rfl⟩
    ext i
    simp [red, nsmul_eq_mul]

end
end GFH26a
