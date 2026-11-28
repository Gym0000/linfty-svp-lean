import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRuleParameter

/-! Specialize an applied Hoare theorem at the actual call site. Specified calls
may be replaced by already checked rules in the local context. The kernel checks
both the resulting proof and its equality to the target proposition. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
open Lean Meta Elab Tactic Term

syntax "replay_short_instance " term " replacing " "[" (ident " => " term),* "]"
  " calls " "[" (ident " => " term),* "]" (" stages " "[" (ident " => " term),* "]")? : tactic

elab_rules : tactic
  | `(tactic|replay_short_instance $orig:term replacing [$[$as:ident => $bs:term],*]
      calls [$[$cs:ident => $ds:term],*] $[stages [$[$ks:ident => $vs:term],*]]?) => withMainContext do
    let proof ← Tactic.elabTerm orig none
    let head := proof.getAppFn
    let .const name levels := head | throwErrorAt orig "expected an applied theorem"
    let c ← getConstInfo name
    let some raw := c.value? true | throwError "missing proof of {name}"
    let mut constants : Std.HashMap Name Expr := {}
    let mut overrides : Std.HashMap Name Expr := {}
    for a in as, b in bs do
      let n ← realizeGlobalConstNoOverloadWithInfo a
      let e ← Tactic.elabTerm b none
      constants := constants.insert n e
    for a in cs, b in ds do
      let n ← realizeGlobalConstNoOverloadWithInfo a
      let e ← Tactic.elabTerm b none
      overrides := overrides.insert n e
    let mut locals : Std.HashMap Name Expr := {}
    if let some keys := ks then
      for key in keys, value in vs.getD #[] do
        locals := locals.insert key.getId (← Tactic.elabTerm value none)
    Term.synthesizeSyntheticMVarsNoPostponing
    -- Keep the let-bound arguments in the original proof shared.
    let body := (mkAppN (raw.instantiateLevelParams c.levelParams levels) proof.getAppArgs).headBeta
    let value := body.replace fun e =>
      if e.isApp && e.getAppFn.isConst then overrides.get? e.getAppFn.constName!
      else if let .const n _ := e then constants.get? n else none
    let value ← if locals.isEmpty then pure value else
      Core.transform value (post := fun e => do
        if let .letE n ty _ body nd := e then
          if let some val := locals.get? n then return .done (.letE n ty val body nd)
        return .done e)
    let goal ← getMainGoal
    let v ← instantiateMVars value
    let expected ← goal.getType
    let actual ← inferType v
    unless ← isDefEq actual expected do throwError "specialized type {actual} differs from target {expected}"
    goal.assign v
    replaceMainGoal []

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.RuleReplay
