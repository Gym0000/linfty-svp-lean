import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixCaller
import Lean.Elab.Tactic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Lean Meta Elab Tactic

-- Select the last writer of each requested slice. The generated proof still
-- has one separation obligation for every intervening write.
private def canonical (v : Expr) : MetaM Expr := do
  if v.getAppFn.isConstOf ``change then return (← unfoldDefinition? v).getD v
  return v

private partial def findSlice (x xs : Expr) : MetaM (Option Nat) := do
  let con ← whnf xs
  if !con.isAppOfArity ``List.cons 3 then return none
  let a := con.getAppArgs
  let left ← canonical x
  let right ← canonical a[1]!
  if left.getAppFn == right.getAppFn && (← isDefEq left right) then return some 0
  return (← findSlice x a[2]!).map Nat.succ

private def membership (g : MVarId) : Nat → MetaM Unit
  | 0 => do let [] ← g.applyConst ``List.Mem.head | throwError "expected a known head"
  | n+1 => do
    let [tail] ← g.applyConst ``List.Mem.tail | throwError "expected a nonempty list"
    membership tail n

private partial def findRead (g : MVarId) (j x : Expr) : MetaM (List MVarId) := do
  let con ← whnf j
  let a := con.getAppArgs
  if con.isAppOfArity ``Journal.entry 1 then
    let some n ← findSlice x a[0]! | throwError "missing input {x}"
    let [mem] ← g.applyConst ``atEntry | throwError "invalid entry"
    membership mem n
    return []
  unless con.isAppOfArity ``Journal.write 3 do throwError "unknown memory journal {j}"
  if let some n ← findSlice x a[2]! then
    let [mem] ← g.applyConst ``latest | throwError "invalid writer"
    membership mem n
    return []
  let [gap,prev] ← g.applyConst ``earlier | throwError "invalid preservation step"
  return gap :: (← findRead prev a[0]! x)

private partial def readList (g : MVarId) (j xs : Expr) : MetaM (List MVarId) := do
  let con ← whnf xs
  if con.isAppOf ``List.nil then
    let [] ← g.applyConst ``readsNil | throwError "invalid empty read"
    return []
  unless con.isAppOfArity ``List.cons 3 do throwError "expected a known list of reads {xs}"
  let [h,t] ← g.applyConst ``readsCons | throwError "invalid read list"
  let a := con.getAppArgs
  return (← findRead h j a[1]!) ++ (← readList t j a[2]!)

elab "slide_read_sources" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOfArity ``Journal.Reads 2 do throwError "expected Journal.Reads, got {target}"
  let a := target.getAppArgs
  replaceMainGoal (← readList g a[0]! a[1]!)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
