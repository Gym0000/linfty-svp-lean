import LinftySVP.Algorithm.Constructors.ExpressionsWidths

/-! Fixed arithmetic reservation computation from one physical size word.
Only seven squarings, one multiplication and fixed setup are emitted.
The numeric envelope is a polynomial in a LOCAL representation parameter;
no traversal count or 3^n factor is squared here. -/
noncomputable section
namespace LinftySVP.Algorithm.BasicRun.ReservationCompute
open Structured Constructors.Expressions

def coefficient : ℕ := 10^60
def amount (S : ℕ) : ℕ := coefficient*(S+1)^128

end LinftySVP.Algorithm.BasicRun.ReservationCompute
