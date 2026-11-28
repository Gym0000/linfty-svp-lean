import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFetchV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitStoreFootprintV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured ArrayKernel C5 SlideSteps SlideMemory RegisterBounds
set_option maxRecDepth 65000

def program := fragment ctl (lowered SlideProgram.install) 0
private def bitsAt (xs : List ℕ) := xs.foldr (fun i mask => 2^i ||| mask) 0

def entryRow : Row :=
  let ptrs := [3,259,261,267,268]
  ⟨⟨⟨bitsAt (257::258::ptrs),bitsAt (258::ptrs),bitsAt ptrs,0⟩,2^268⟩,.any⟩

private def infer (P : Program) (entry : Row) := Id.run do
  let ops := P.toArray
  let mut mem : Array (Option Row) := Array.replicate (ops.size+1) none
  let mut todo := [(0,entry)]
  for _ in [0:(ops.size+1)*1400] do
    let (pc,inRow)::rest := todo | break
    todo := rest
    if h : pc < mem.size then
      let old := mem[pc]
      let row := (old.map (fun prev => prev.join inRow)).getD inRow
      if old != some row then
        mem := mem.set pc (some row)
        if let some o := ops[pc]? then
          match o with
          | .jmpPos r target =>
            todo := (target,yesRow row r)::todo
            if !(regMark row.marks r).1 .positive then todo := (pc+1,fallRow row)::todo
          | _ => todo := (pc+1,nextRow pc row o)::todo
  return mem

private inductive Tree | leaf (r : Row) | split (a b : Tree)
  deriving Lean.ToExpr

private def Tree.read : Tree → Chart
  | .leaf r, _ => r
  | .split a b,i => if i%2=0 then a.read (i/2) else b.read (i/2)

private def pack (a : Array (Option Row)) : ℕ → ℕ → ℕ → Tree
  | 0,p,_ => .leaf ((a[p]?.join).getD ⟨⟨{atMostOne := 8},0⟩,.any⟩)
  | n+1,p,stride => .split (pack a n p (2*stride)) (pack a n (p+stride) (2*stride))

private def candidate : Tree := eval% (let a := infer program entryRow; pack a a.size.size 0 1)

def chart : Chart := candidate.read

private def liveRow (pc : ℕ) (o : Instr) :=
  (chart pc).marks.core.get 3 .atMostOne || checkRow chart pc o

private theorem checked : VisitAccess.verifyRows liveRow 0 program=true := by decide +kernel

theorem quiet : program.all ShortBank.quiet=true := by decide +kernel

theorem fetch_ok {fp pc o u} (hp : 257<fp) (h : (chart pc).TrueAt fp u) (fetch : program[pc]?=some o) :
    checkRow chart pc o=true := by
  have valid : liveRow pc o=true := by simpa using VisitAccess.atFetch program checked fetch
  rcases Bool.or_eq_true_iff.mp valid with dead|ok
  · have small : u 3≤1 := ((regValid h.1 3).1 .atMostOne dead)
    have ptr := h.2.2
    omega
  · exact ok

theorem atState {fp} (hp : 257<fp) {s : State} (start : (chart s.pc).TrueAt fp s.mem) {k v}
    (reach : v∈(run program k s).support) : (chart v.pc).TrueAt fp v.mem :=
  VisitAccess.invariant (I := fun pc u => (chart pc).TrueAt fp u) quiet start (fun _ _ _ _ h o fetch => checked_step hp o (fetch_ok hp h fetch) h) k v reach

theorem dataAt {fp pc o u} (hp : 257<fp) (h : (chart pc).TrueAt fp u) (fetch : program[pc]?=some o) :
    AccessAt fp pc u o := local_access hp h.1 h.2.1 o (Bool.and_eq_true_iff.mp (fetch_ok hp h fetch)).1

theorem entry_holds {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r) (dir wp cnt : ℕ)
    (pos : 0<r) {u : Memory} (pre : Known (SlidePlacedInstall.inputs l a dir wp cnt) u) :
    (chart 0).TrueAt l.fp u := by
  change entryRow.TrueAt l.fp u
  have fp := l.high
  have bp := l.basisHigh
  have zp := l.coeffHigh
  have dst := l.outHigh
  simp only [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,SlidePlacedInstall.inputFields,SlideFrame.memoryFields,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,field,scalar_holds] at pre
  obtain ⟨base,rows,rank,src,coeff,out,work,_⟩ := pre
  refine ⟨?_,trivial,base⟩
  intro k hk
  constructor
  · intro b hit
    cases b <;> simp only [entryRow,bitsAt,List.foldr_cons,List.foldr_nil,Marks.get,Facts.get,Facts.mask,
      Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit,Bool.or_false,Bool.or_eq_true,
      decide_eq_true_eq,Bool.false_eq_true] at hit
    case nonneg => rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Bound.holds,loc,SlidePlacedInstall.Layout.base] <;> omega
    case positive => rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Bound.holds,loc,SlidePlacedInstall.Layout.base] <;> omega
    case address => rcases hit with rfl|rfl|rfl|rfl|rfl <;> simp_all [Bound.holds,loc,SlidePlacedInstall.Layout.base] <;> omega
  · intro hit
    change (2^268 : ℕ).testBit k=true at hit
    have eq : 268=k := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hit
    subst k
    simpa [loc,SlidePlacedInstall.Layout.base] using work.ge

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
