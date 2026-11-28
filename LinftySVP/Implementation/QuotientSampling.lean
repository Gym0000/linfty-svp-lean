import LinftySVP.Grid.Quotient
import LinftySVP.Random.BoundedUniform
import LinftySVP.Superlattice.Construction
import LinftySVP.Preprocessing.MatrixEncoding
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion

/-!
# Finite sampling transports

These are distribution and finite-arithmetic bridges, not additional RAM
instructions. The finite sampler is exactly T22's sampler; timeouts remain
explicit. The representative equivalence uses descending triangular reduction
and explicit mixed radix digits, without enumerating quotient classes.
-/

noncomputable section

namespace LinftySVP.Implementation

open scoped ENNReal

/-- Positive integers below `m`, represented by one bounded integer draw. -/
def positiveFinEquiv (m : ℕ) [NeZero m] : Fin (m - 1) ≃ {a : Fin m // a ≠ 0} where
  toFun a := ⟨⟨a.val + 1, by omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp at this⟩
  invFun a := ⟨a.val.val - 1, by
    have hpos : a.val.val ≠ 0 := by
      intro h
      exact a.property (Fin.ext h)
    have := a.val.isLt
    omega⟩
  left_inv a := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have hpos : a.val.val ≠ 0 := by
      intro h
      exact a.property (Fin.ext h)
    dsimp
    omega

/-- The standard explicit base-p digit equivalence, followed coordinatewise
by `Fin p ≃ ZMod p`. Its inverse reads digits using division and remainder. -/
def basePVectorEquiv (n p : ℕ) [NeZero p] : Fin (p ^ n) ≃ GFH26a.V n p :=
  finFunctionFinEquiv.symm.trans
    (Equiv.piCongrRight (fun _ => (ZMod.finEquiv p).toEquiv))

@[simp] theorem basePVectorEquiv_zero (n p : ℕ) [NeZero p] :
    basePVectorEquiv n p 0 = 0 := by
  apply (basePVectorEquiv n p).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Fin.ext
  change 0 = ∑ i : Fin n, _
  simp [Equiv.piCongrRight]

/-- The one integer in `{1,...,p^n-1}` is converted into the actual nonzero
sample space of T07, with no linear search through the finite field. -/
def nonzeroVectorEquiv (n p : ℕ) [NeZero p] :
    Fin (p ^ n - 1) ≃ {u : GFH26a.V n p // u ≠ 0} :=
  (positiveFinEquiv (p ^ n)).trans
    ((basePVectorEquiv n p).subtypeEquiv (by
      intro a
      constructor
      · intro ha hz
        apply ha
        apply (basePVectorEquiv n p).injective
        simpa using hz
      · intro ha hz
        apply ha
        simp [hz]))

theorem nonzeroVector_count_pos {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    0 < p ^ n - 1 := by
  have h : p ≤ p ^ n := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hn
  omega

/-! ## Concrete HNF representatives of the actual grid quotient -/







/-! ## Discharging lattice equality from the actual L7 grid-basis call -/





/-! ## Independent bounded draws in each pivot coordinate -/

end LinftySVP.Implementation
