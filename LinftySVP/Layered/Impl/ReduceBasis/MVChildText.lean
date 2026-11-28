import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBank
import Lean

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ChildText
open Algorithm Structured C5
open Lean Meta Elab Term

/-- Specialize the upstream text-producing functions on their code field.
The exported equalities below are checked by definitional reduction. -/
private partial def specialize (s t e : Expr) : MetaM Expr := do
  if !(e.containsFVar s.fvarId!) then return e
  if e.isAppOf ``SlideOracle.Interface.code && e.getAppArgs.back! == s then return t
  if let .proj _ 0 obj := e then
    if obj == s then return t
  let builders := [``SlideProgram.shortVia,``SlideProgram.slide,``SlideProgram.slideLoop,``SlideProgram.oneTour,
    ``SlideProgram.tour,``SlideProgram.primalSweep,``SlideProgram.sweepMove,``SlideProgram.moveAt,
    ``SlideProgram.primal,``SlideProgram.dualMove,``SlideCalls.ask,``SlideQuery.code]
  if e.getAppFn.isConst && builders.contains e.getAppFn.constName! then
    if let some body ← unfoldDefinition? e then return ← specialize s t body
  match e with
  | .app f x => return mkApp (← specialize s t f) (← specialize s t x)
  | .letE _ _ val b _ => specialize s t (b.instantiate1 val)
  | .mdata _ v => specialize s t v
  | _ => throwError "unhandled use of the oracle in slide text: {e}"

elab "oracle_text% " source:term:max body:term:max : term => do
  let f ← elabTerm source none
  let t ← elabTerm body (some (mkConst ``Text))
  lambdaTelescope f fun xs e => do
    unless xs.size == 1 do throwError "expected one provider argument"
    specialize xs[0]! t e

def short (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.shortVia s) t

def ask (t : Text) (m d src dst : ℕ) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideCalls.ask s m d src dst) t

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ChildText
