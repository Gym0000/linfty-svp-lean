import LinftySVP.Layered.Impl.Gamma.Pivot
import LinftySVP.Search.TerminalOriginalDirectoryOrder

/-! Quotient labels on actual root outputs, including accepted composites.
The signed floor and the very Bézout coefficient used by ZMod matter here. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Moments

theorem terminal_pivot {r : Reduction} {a : Input} {d : GridData a.n} {z xs ys}
    (reached : TerminalAt r a d z xs ys) :
    2 ≤ d.gamma.p ∧ (∀ i, d.gamma.u i < d.gamma.p) ∧ ∃ j, pivot d.gamma.u = some j := by
  obtain ⟨⟨ell,_,g,⟨g₀,⟨p,prime,generated⟩,reduced⟩,root⟩,_,_⟩ := reached
  have hp := (primeSearchLower_ge_two a.B ell).trans (primeLoop_range _ _ _ _ _ _ prime).1
  obtain ⟨A,_,rfl,_⟩ := reduced_return reduced
  obtain ⟨rfl,_⟩ := root_return root
  change 2 ≤ g₀.p ∧ (∀ i, g₀.u i < g₀.p) ∧ ∃ j, pivot g₀.u = some j
  rw [gamma_prime_tag generated]
  refine ⟨hp,(gamma_digits (by omega : 0 < p) generated),Gamma.Pivot.exists_pivot ?_⟩
  obtain ⟨x,hx,hg⟩ := andThen_ok generated
  let ix : Fin (p^a.n-1) := ⟨x,uniform_lt hx⟩
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hg
  have eqn := congrArg Model.Gamma.u hg
  let : NeZero p := ⟨by omega⟩
  intro hu
  apply (Implementation.nonzeroVectorEquiv a.n p ix).property
  funext i
  rw [Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate]
  have zero := congrFun (eqn.symm.trans hu) i
  change Model.digit p (x+1) i.val = 0 at zero
  change (Model.digit p (x+1) i.val : ZMod p) = 0
  rw [zero]
  simp

theorem inverse_digit {p k : ℕ} (small : k < p) :
    (k : ZMod p)⁻¹ = (Nat.gcdA k p : ℤ) := by
  cases p with
  | zero => omega
  | succ p =>
    change (Nat.gcdA ((k : ZMod (p+1)).val) (p+1) : ℤ) = (_ : ZMod (p+1))
    rw [ZMod.val_natCast_of_lt small]

def coordinate {n : ℕ} (B : RationalBasis n) (x z : Vec n) (j : Fin n) :=
  (rationalInverse B).mulVec (x-z) j

end LinftySVP.Layered.Main.Impl.Terminal.Label
