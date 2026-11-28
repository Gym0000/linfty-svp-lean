import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellFlowCheck

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
open Algorithm Structured Kit ArrayKernel RegisterBounds

private def index (pc : ℕ) (lane : Bool) := 2*pc+lane.toNat

/-- Infer a candidate by propagating both jump edges and meeting at joins.
Only the subsequently checked local implications are used by the soundness theorem. -/
def infer (p : Program) (initial : Info) : Array (Option Info) := Id.run do
  let prog := p.toArray
  let n := 2*(prog.size+1)
  let mut table := Array.replicate n none
  let mut work := #[edge 0 false initial]
  let mut next := 0
  for _ in [0:4*n*1300+1] do
    let some item := work[next]? | break
    next := next+1
    let i := index item.pc item.lane
    if ok : i<table.size then
      let old := table[i]
      let s := (old.map (Info.meet item.info)).getD item.info
      if old != some s then
        table := table.set i (some s)
        if let some o := prog[item.pc]? then
          for child in edges item.pc item.lane s o do
            work := work.push child
  return table

inductive Tree
  | leaf (val : Option Info)
  | node (even odd : Tree)
  deriving Inhabited, Lean.ToExpr

def Tree.get : Tree → ℕ → Option Info
  | .leaf v, _ => v
  | .node a b, i => if i%2=0 then a.get (i/2) else b.get (i/2)

private def treeOf (a : Array (Option Info)) : ℕ → ℕ → ℕ → Tree
  | 0, start, _ => .leaf (a[start]?.join)
  | k+1, start, stride => .node (treeOf a k start (2*stride)) (treeOf a k (start+stride) (2*stride))

def candidate (p : Program) (initial : Info) : Tree :=
  let t := infer p initial
  treeOf t t.size.size 0 1

def Tree.chart (tree : Tree) : Chart := fun pc lane => tree.get (index pc lane)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
