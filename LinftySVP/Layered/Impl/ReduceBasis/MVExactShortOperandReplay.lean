import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceSpan
import Lean

/-! Recheck the existing compositional execution proofs with the strengthened
span. Only declarations referring to the changed semantics need an image.
The Lean kernel checks each specialized constructor and proof. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.OperandReplay
open Lean Elab Command
open LinftySVP.Layered.Main.Impl.Kit
open private Kit.Steps.testSpan Kit.Steps.transferSpan from LinftySVP.Layered.Impl.Kit

private def copies : Name := `LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.OperandProofs
private def renamed (n : Name) := copies ++ n
private abbrev Names := Std.HashMap Name Name
private abbrev ReplayM := StateT Names CoreM

private def primitive : Names := .ofList [
  (``Span,``OperandSpan),(``Span.run,``OperandSpan.run),(``Span.prefix,``OperandSpan.prefix),
  (``Span.time,``OperandSpan.time),(``Span.join,``OperandSpan.join),(``Steps,``OperandSteps),
  (``Steps.atom,``OperandSteps.atom),(``Steps.skip,``OperandSteps.skip),
  (``Kit.Steps.testSpan,``OperandSpan.test),(``Kit.Steps.transferSpan,``OperandSpan.transfer)]

private def image (tab : Names) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    match e with
    | .const n ls => return .done (.const (tab.getD n n) ls)
    | .proj n k x => return .done (.proj (tab.getD n n) k x)
    | _ => return .done e)

private def relevant (n : Name) : Bool := n.toString.contains "LinftySVP.Layered."

private def record (n v : Name) : ReplayM Unit := modify (·.insert n v)

private def recheck (d : Declaration) : CoreM Unit := do
  try addDecl d
  catch err => throwError "checking {d.getTopLevelNames}\n{err.toMessageData}"

mutual
private partial def visit (n : Name) : ReplayM Unit := do
  if !relevant n || (← get).contains n then return
  let env ← getEnv
  if env.contains (renamed n) then
    record n (renamed n)
    return
  let some c := env.find? n | return
  record n n
  match c with
  | .inductInfo ind =>
    let mut group := #[]
    for k in ind.all do
      let .inductInfo i ← getConstInfo k | throwError "expected an inductive declaration {k}"
      record k k
      let mut ctors := #[]
      for cn in i.ctors do
        let ct ← getConstInfo cn
        record cn cn
        ctors := ctors.push ({name := cn,type := ct.type} : Constructor)
      group := group.push ({name := k,type := i.type,ctors := ctors.toList} : InductiveType)
    let mut change := false
    for i in group do
      change := (← changed i.type) || change
      for ct in i.ctors do change := (← changed ct.type) || change
    if !change then return
    for i in group do
      record i.name (renamed i.name)
      for ct in i.ctors do record ct.name (renamed ct.name)
    let tab ← get
    let types ← group.toList.mapM fun i => do
      let ctors ← i.ctors.mapM fun ct => return {name := renamed ct.name,type := ← image tab ct.type : Constructor}
      return {name := renamed i.name,type := ← image tab i.type,ctors : InductiveType}
    recheck (.inductDecl ind.levelParams ind.numParams types false)
  | .ctorInfo v =>
    visit v.induct
    if (← get).getD v.induct v.induct != v.induct then record n (renamed n)
  | .recInfo v =>
    for ind in v.all do visit ind
    let tab ← get
    if v.all.any (fun i => tab.getD i i != i) then record n (renamed n)
  | .thmInfo v =>
    if !(← changed v.type) then return
    let _ ← changed v.value
    let tab ← get
    recheck (.thmDecl {v with name := renamed n, type := (← image tab v.type), value := (← image tab v.value), all := [renamed n]})
    record n (renamed n)
  | .defnInfo v =>
    let typeChanged ← changed v.type
    let bodyChanged ← changed v.value
    if !(typeChanged || bodyChanged) then return
    let tab ← get
    recheck (.defnDecl {v with name := renamed n, type := (← image tab v.type), value := (← image tab v.value), all := [renamed n]})
    record n (renamed n)
  | .opaqueInfo v =>
    if !(← changed v.type) then return
    let _ ← changed v.value
    let tab ← get
    recheck (.opaqueDecl {v with name := renamed n, type := (← image tab v.type), value := (← image tab v.value), all := [renamed n]})
    record n (renamed n)
  | _ => pure ()

private partial def changed (e : Expr) : ReplayM Bool := do
  let names := e.getUsedConstants
  for n in names do visit n
  let tab ← get
  return names.any (fun n => tab.getD n n != n)
end

/-- Import a source rule into the operand-checked execution semantics. -/
elab "replay_operand_rules " ids:ident+ : command => do
  let targets ← ids.mapM fun id => liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  liftCoreM do
    let (_,tab) ← (targets.forM visit).run primitive
    for n in targets do
      unless tab.getD n n == renamed n do throwError "the rule {n} has no new operand evidence"

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.OperandReplay
