import Lean
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPaid

/-! Specialize a finite proof of controller composition to the checked Hoare rules.
Every occurrence of an old rule is replaced explicitly, then the kernel checks
the resulting theorem against the correspondingly substituted statement. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
open Lean Elab Command

private def replaceRules (map : Std.HashMap Name Name) (e : Expr) := e.replace fun t =>
  match t with
  | .const n levels => (map.get? n).map fun target => .const target levels
  | _ => none

syntax "replay_short_rule " ident " from " ident " replacing " "[" (ident " => " ident),* "]"
  (" := " term)? : command

elab_rules : command
  | `(replay_short_rule $dst from $src replacing [$[$as:ident => $bs:ident],*] $[:= $replacement:term]?) => do
    let name := (← getCurrNamespace) ++ dst.getId
    let original ← liftCoreM (realizeGlobalConstNoOverloadWithInfo src)
    let mut pairs : Std.HashMap Name Name := {}
    for a in as, b in bs do
      pairs := pairs.insert (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a))
        (← liftCoreM (realizeGlobalConstNoOverloadWithInfo b))
    liftTermElabM do
      let c ← getConstInfo original
      let type := replaceRules pairs c.type
      let val ← match replacement with
        | some stx => do
          let e ← Term.elabTermEnsuringType stx type
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        | none => do
          let some proof := c.value? true | throwError "missing proof of {original}"
          pure (replaceRules pairs proof)
      addDecl (.thmDecl {name,type,value := val,levelParams := c.levelParams})

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
