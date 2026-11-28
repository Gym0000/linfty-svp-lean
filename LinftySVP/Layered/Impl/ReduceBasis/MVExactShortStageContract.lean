import Lean
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelAccess

/-! Reuse an intermediate Hoare rule from a composed proof. The extracted
term retains the original parameters and definitions. It is checked as a new
theorem before use with a stronger instruction invariant. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.StageContract
open Lean Meta Elab Command

private partial def takeStage (key : Name) (e : Expr) : Option Expr := do
  match e with
  | .lam n t b bi => return .lam n t (← takeStage key b) bi
  | .letE n t v b nd =>
    if n=key then return v
    let body ← takeStage key b
    if !body.hasLooseBVar 0 then return body.instantiate1 v
    return .letE n t v body nd
  | .mdata _ b => takeStage key b
  | .app .. =>
    let head := e.getAppFn
    if head.isConstOf ``id then
      let args := e.getAppArgs
      if args.size≥2 then return ← takeStage key (mkAppN args[1]! (args.extract 2 args.size))
    if head.isLambda then return ← takeStage key e.headBeta
    none
  | _ => none

elab "extract_short_stage " dst:ident " from " src:ident " using " key:ident : command => do
  let parent ← liftCoreM (realizeGlobalConstNoOverloadWithInfo src)
  let name := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let c ← getConstInfo parent
    let some proof := c.value? true | throwError "no proof body for {parent}"
    let some value := takeStage key.getId proof | throwError "no local rule {key} on the composition path of {parent}"
    let type ← inferType value
    unless ← isProp type do throwError "{key} does not denote a proof"
    addDecl (.thmDecl {name,type,value,levelParams := c.levelParams})

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.StageContract
