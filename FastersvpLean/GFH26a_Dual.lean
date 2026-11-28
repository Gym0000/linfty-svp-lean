import Mathlib
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-! ## Modelling notes
We work in real Euclidean space, with full-rank discrete `ℤ`-submodules.
Determinants mean positive covolumes for Euclidean volume; inclusions are non-strict.
The dual is the integer-valued inner-product dual, not an abstract module dual.
The index hypothesis abstracts the kernel construction in Equation (4).
The final theorem is conditional ONLY on the two explicitly named reciprocal
covolume identities for L and M. These identities are not proved here.
All lattice/discreteness assumptions, including those on the duals needed for
Mathlib's covolume/index formula, are explicit. No primality is needed once the
index is given. The inclusion L ≤ M* follows directly from symmetry of the
inner product, so it does not require a double-dual hypothesis.
-/

namespace GFH26a.EuclideanDual

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The integer-valued Euclidean inner-product dual. -/
def dual {n : ℕ} (L : Submodule ℤ (E n)) : Submodule ℤ (E n) :=
  LinearMap.BilinForm.dualSubmodule (innerₗ (E n)) L

/-- Lemma 3.1 (Index and determinant). The construction in Equation (4) satisﬁes
pΛ ⊂ M ⊂ Λ, [Λ : M ] = p,
and
L ⊂ Γ, [Γ : L] = p, det Γ = det L / p.

The proof states: “Duality reverses inclusion”. -/
theorem dual_antitone {n : ℕ} {M Λ : Submodule ℤ (E n)} (h : M ≤ Λ) :
    dual Λ ≤ dual M := by
  intro x hx y hy
  exact hx y (h hy)

/-- Lemma 3.1 (Index and determinant). The construction in Equation (4) satisﬁes
pΛ ⊂ M ⊂ Λ, [Λ : M ] = p,
and
L ⊂ Γ, [Γ : L] = p, det Γ = det L / p.

The proof states: “det M = p det Λ”. -/
theorem covolume_eq_index_mul {n p : ℕ} (M Λ : Submodule ℤ (E n))
    [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : M ≤ Λ) (hi : M.toAddSubgroup.relIndex Λ.toAddSubgroup = p) :
    ZLattice.covolume M = (p : ℝ) * ZLattice.covolume Λ := by
  have hr := ZLattice.covolume_div_covolume_eq_relIndex' M Λ h
  rw [hi] at hr
  exact (div_eq_iff (ZLattice.covolume_ne_zero Λ)).mp hr

end
end GFH26a.EuclideanDual
