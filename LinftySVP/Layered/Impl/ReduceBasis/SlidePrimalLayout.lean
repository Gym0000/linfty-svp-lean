import LinftySVP.Layered.Impl.ReduceBasis.SlidePlacedInstallRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeTransaction

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

structure Layout (m d : ℕ) (old : List Query) where
  fp : ℕ
  bp : ℕ
  dst : ℕ
  desc : ℕ
  data : ℕ
  high : 257<desc
  descEnd : desc+5*(old.length+1) ≤ data
  logBeforeB : data+SlidePort.wordsUsed old+d+2*(m*d) ≤ bp
  logBeforeDst : data+SlidePort.wordsUsed old+d+2*(m*d) ≤ dst
  basisEnd : bp+2*(m*d) ≤ fp
  resultEnd : dst+2*(d*d) ≤ fp

def Layout.cp {m d old} (l : Layout m d old) := l.fp+96
def Layout.rp {m d old} (l : Layout m d old) := l.desc+5*old.length
def Layout.zp {m d old} (l : Layout m d old) := l.data+SlidePort.wordsUsed old

macro "primal_layout" l:ident : tactic => `(tactic|
  (have := Layout.high $l; have := Layout.descEnd $l; have := Layout.logBeforeB $l
   have := Layout.logBeforeDst $l; have := Layout.basisEnd $l; have := Layout.resultEnd $l
   try simp only [Layout.cp,Layout.rp,Layout.zp,SlideCalls.frameWords] at *
   omega))

def Layout.ask {m d old} (l : Layout m d old) : SlideAsk.Layout m d where
  fp := l.fp
  rp := l.rp
  dst := l.zp
  src := l.bp
  work := l.cp
  high := by primal_layout l
  frameEnd := le_rfl
  input := ⟨⟨by primal_layout l,Or.inl l.basisEnd⟩,by primal_layout l⟩
  header := ⟨⟨by primal_layout l,Or.inl (by primal_layout l)⟩,by primal_layout l⟩
  payload := ⟨⟨by primal_layout l,Or.inl (by primal_layout l)⟩,by primal_layout l⟩
  order := by primal_layout l
  apart := Or.inr (by primal_layout l)

theorem Layout.prior {m d old} (l : Layout m d old) : SlideAsk.Prior l.ask old l.desc l.data where
  descCursor := rfl
  dataCursor := rfl
  belowData := by change l.rp+5 ≤ l.data; primal_layout l
  descriptors := ⟨⟨l.high,Or.inl (by change l.desc+5*old.length ≤ l.fp; primal_layout l)⟩,
    by change l.desc+5*old.length ≤ l.cp; primal_layout l⟩
  payload := ⟨⟨by change 257<l.data; primal_layout l,Or.inl (by change l.data+SlidePort.wordsUsed old ≤ l.fp; primal_layout l)⟩,
    by change l.data+SlidePort.wordsUsed old ≤ l.cp; primal_layout l⟩

def Layout.child {m d old} (l : Layout m d old) : SlidePlacedInstall.Layout m d where
  fp := l.cp
  bp := l.bp
  zp := l.zp
  dst := l.dst
  high := by primal_layout l
  basisHigh := by primal_layout l
  coeffHigh := by primal_layout l
  outHigh := by primal_layout l
  basisEnd := by primal_layout l
  coeffEnd := by primal_layout l
  outEnd := by primal_layout l

def fixed {m d old} (l : Layout m d old) (B : Mat m d) :=
  [field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 10 l.dst,field l.fp 11 l.cp,basis l.bp B]
def entry {m d old} (l : Layout m d old) (B : Mat m d) (u : Memory) :=
  SlideMemory.Known ([reg 3 l.fp,field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 old.length]++fixed l B) u ∧
    SlideDurable.Packed u old l.desc l.data

def wires {m d old} (l : Layout m d old) : List Wire :=
  [⟨0,0,m⟩,⟨1,1,d⟩,⟨2,2,l.bp⟩,⟨4,18,l.zp⟩,⟨10,10,l.dst⟩,⟨14,14,l.rp+5⟩,
   ⟨15,15,l.zp+d+2*(m*d)⟩,⟨16,16,old.length+1⟩]

def result {m d old} (o : Oracle) (B : Mat m d) (l : Layout m d old) (u : Memory) :=
  let r := C5.primal o B
  SlideMemory.Known [reg 3 l.fp,field l.fp 12 r.localOps,field l.fp 13 r.peak,field l.fp 14 (l.rp+5),
    field l.fp 15 (l.zp+d+2*(m*d)),field l.fp 16 (old.length+1),field l.fp 17 0,change l.dst r.out] u ∧
    SlideDurable.Packed u (old++r.calls) l.desc l.data

def afterAsk {m d old} (o : Oracle) (B : Mat m d) (l : Layout m d old) :=
  let q := C5.query o B
  SlideAsk.returned B (o B).out SlideShort.low l.fp l.rp l.zp (o B).work 0 0 q.localOps q.peak old.length 18++
    (field l.fp 17 0 :: fixed l B)

def childArgs {m d} (o : Oracle) (B : Mat m d) : SlidePort.Args m d := {basis := B,coeff := (o B).out}
def request : List (ℕ × ℕ) := [(0,0),(1,1),(2,2),(4,18),(10,10)]

def area {m d old} {o : Oracle} (s : SlideOracle.Interface o) (l : Layout m d old) :=
  SlideNested.startArea l.fp ∪ SlideAsk.area s l.ask 18 ∪ (prepArea l.cp ∪ SlidePlacedInstall.area l.child ∪ resumeArea l.fp)
noncomputable def installationFee {m d old} (o : Oracle) (B : Mat m d) (l : Layout m d old) :=
  SlideBudget.actual (SlidePlacedInstall.run l.child (childArgs o B) (l.rp+5) (l.zp+d+2*(m*d)) (old.length+1))
noncomputable def fee {m d old} (o : Oracle) (B : Mat m d) (l : Layout m d old) :=
  26+((C5.query o B).work+SlideAsk.overhead B (o B).out)+(79+installationFee o B l+63)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimal
