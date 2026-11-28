import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRuleReplay

/-! Recheck a controller rule with a parameter for an explicitly named child
contract. Parameters are bound in the result and can be filled by any proof
of that contract. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
open Lean Meta Elab Command

syntax "replay_short_with " ident "(" ident " : " term ")" " from " ident " replacing "
  "[" (ident " => " term),* "]" : command

elab_rules : command
  | `(replay_short_with $dst ($arg : $argType) from $src replacing [$[$as:ident => $bs:term],*]) => do
    let name := (← getCurrNamespace) ++ dst.getId
    let original ← liftCoreM (realizeGlobalConstNoOverloadWithInfo src)
    let names ← as.mapM (fun id => liftCoreM (realizeGlobalConstNoOverloadWithInfo id))
    liftTermElabM do
      let argTy ← Term.elabType argType
      withLocalDeclD arg.getId argTy fun x => do
        let mut table : Std.HashMap Name Expr := {}
        for a in names, b in bs do
          let e ← Term.elabTerm b none
          Term.synthesizeSyntheticMVarsNoPostponing
          let value ← instantiateMVars e
          if value.hasMVar then throwErrorAt b "the replacement still has implicit arguments"
          table := table.insert a value
        let c ← getConstInfo original
        let some body := c.value? true | throwError "missing proof of {original}"
        let specialize (e : Expr) := e.replace fun t => match t with
          | .const n _ => table.get? n
          | _ => none
        let type ← mkForallFVars #[x] (specialize c.type)
        let value ← mkLambdaFVars #[x] (specialize body)
        addDecl (.thmDecl {name,type,value,levelParams := c.levelParams})

syntax "short_rule_type " ident " from " ident " replacing " "[" (ident " => " ident),* "]" : command

elab_rules : command
  | `(short_rule_type $dst from $src replacing [$[$as:ident => $bs:ident],*]) => do
    let name := (← getCurrNamespace) ++ dst.getId
    let original ← liftCoreM (realizeGlobalConstNoOverloadWithInfo src)
    let mut table : Std.HashMap Name Name := {}
    for a in as, b in bs do
      table := table.insert (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a))
        (← liftCoreM (realizeGlobalConstNoOverloadWithInfo b))
    liftTermElabM do
      let c ← getConstInfo original
      let value := c.type.replace fun t => match t with
        | .const n levels => (table.get? n).map fun target => .const target levels
        | _ => none
      unless ← isProp value do throwError "expected a proposition for {original}"
      addDecl (.defnDecl {name,type := .sort .zero,value,levelParams := c.levelParams,hints := .abbrev,safety := .safe})

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
