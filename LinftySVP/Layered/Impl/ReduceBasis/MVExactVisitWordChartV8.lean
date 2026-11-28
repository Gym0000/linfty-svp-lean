import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitStoredWordsV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFutureReadV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallRangesV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
open Algorithm Structured Kit ArrayKernel VisitAccess
local notation "installProgram" => VisitRanges.program
set_option maxRecDepth 40000

private def inferTags (P : Program) := Id.run do
  let ops := P.toArray
  let mut table : Array (Option Tags) := Array.replicate (ops.size+1) none
  let mut todo : List (ℕ × Tags) := [(0,{})]
  for _ in [0:(ops.size+1)*520] do
    let (pc,incoming)::tail := todo | break
    todo := tail
    if h : pc < table.size then
      let old := table[pc]
      let row := (old.map (fun x => x.join incoming)).getD incoming
      if old != some row then
        table := table.set pc (some row)
        if let some o := ops[pc]? then
          let out := after row o
          todo := (pc+1,out)::todo
          if let .jmpPos _ dest := o then todo := (dest,out)::todo
  return table

private inductive Tree | leaf (s : Tags) | fork (a b : Tree)
  deriving Lean.ToExpr

private def Tree.read : Tree → ℕ → Tags
  | .leaf s,_ => s
  | .fork a b,i => if i%2=0 then a.read (i/2) else b.read (i/2)
private def pack (t : Array (Option Tags)) : ℕ → ℕ → ℕ → Tree
  | 0,i,_ => .leaf ((t[i]?.join).getD {})
  | n+1,i,k => .fork (pack t n i (2*k)) (pack t n (i+k) (2*k))

private def tree : Tree := eval% (let t := inferTags installProgram; pack t t.size.size 0 1)
def tags : ℕ → Tags := tree.read

def needed (pc : ℕ) (s : Tags) : Instr → Bool
  | .store _ v => !s.pending.testBit v || decide (pc=43 ∧ v=152)
  | .jmpPos r n => !s.pending.testBit r || (soon installProgram r 4 n && soon installProgram r 4 (pc+1)) ||
      decide (pc=212 ∧ r=73 ∧ n=215) || decide (pc=252 ∧ r=58)
  | _ => true

def rowOK (pc : ℕ) (o : Instr) :=
  let s := tags pc
  let z := after s o
  decide (s.pending<2^257 ∧ s.tiny<2^257) && needed pc s o &&
    z.supplies (tags (pc+1)) && (match o with | .jmpPos _ d => z.supplies (tags d) | _ => true)

private theorem checkAll : verifyRows rowOK 0 installProgram=true := by decide +kernel

theorem wordRow {pc o} (hit : installProgram[pc]?=some o) :
    ((tags pc).pending<2^257 ∧ (tags pc).tiny<2^257) ∧ needed pc (tags pc) o=true ∧
      (after (tags pc) o).supplies (tags (pc+1))=true ∧
      (∀ r d, o=.jmpPos r d → (after (tags pc) o).supplies (tags d)=true) := by
  have good : rowOK pc o=true := by simpa using atFetch installProgram checkAll hit
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨good.1.1.1,good.1.1.2,good.1.2,by rintro r d rfl; exact good.2⟩

theorem zeroTags : tags 0={} := by decide +kernel

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
