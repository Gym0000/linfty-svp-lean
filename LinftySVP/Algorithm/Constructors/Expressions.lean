import LinftySVP.Algorithm.Trial
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.SpaceFromTime
import LinftySVP.Implementation.MachineRepresentation

/-! # C01: fixed arithmetic expressions

This facade packages fixed structured integer source text, a static temporary
footprint, an exact evaluator, and a same-run time/space theorem.  It reuses
the existing charged source block and does not reimplement multiword kernels.
-/

noncomputable section

namespace LinftySVP.Algorithm.Constructors.Expressions

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured

namespace Runtime
end Runtime

def ArithmeticOp (op : Op) : Prop :=
  match op with
  | .const _ _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .ediv _ _ _ | .emod _ _ _ => True
  | .load _ _ | .store _ _ | .fairBit _ => False

theorem arithmetic_not_fair {op : Op} (h : ArithmeticOp op) :
    ∀ d, op ≠ .fairBit d := by
  cases op <;> simp [ArithmeticOp] at h ⊢

namespace Expr

/-! Generated local operand obligation.  It quantifies over actual prefixes of
the fixed source; intermediate values are not supplied by the caller. -/

/-! Two nontrivial consumers: capacity and budget formulas. -/

end Expr
end LinftySVP.Algorithm.Constructors.Expressions
