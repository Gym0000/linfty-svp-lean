import LinftySVP.Layered.Impl.ReduceBasis.SlideAskAllowance

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def transformed {m d} (o : Oracle) (B : Mat m d) (k : ℕ) := C5.applyChange B (C5.slide o B k).out
def projected {m d} (o : Oracle) (B : Mat m d) (k : ℕ) := C5.block (transformed o B k) 0 k
def measure {m d} (o : Oracle) (B : Mat m d) (k : ℕ) :=
  width B+width (transformed o B k)+width (projected o B k)+width (intMatrixRat (C5.slide o B k).out)+
    zwidth (o (projected o B k)).out

theorem model (o : Oracle) {m d} (B : Mat m d) (k : ℕ) :
    let r := C5.slide o B k
    let H := projected o B k
    let q := C5.query o H
    let n := measure o B k
    C5.shortVia o B k=⟨r.out.mulVec (first q.out),r.localOps+q.localOps+arithmeticFee n,
      r.calls++[SlideHistory.record o H],max (max r.peak q.peak) n⟩ := by
  simp only [C5.shortVia,C5.ArithmeticProof.matRead,Bind.bind,Pure.pure,C5.paid,C5.arithmetic,
    transformed,projected,measure,query,SlideHistory.record,Nat.add_zero,List.append_nil,max_zero,
    Nat.add_assoc,max_assoc]

/-- Ordered parent storage of the selected change, two projection planes and the log. -/
structure Layout (m d k : ℕ) (qs : List Query) where
  fp : ℕ
  bp : ℕ
  dst : ℕ
  desc : ℕ
  data : ℕ
  up : ℕ
  high : 257<fp
  basisStart : fp+96 ≤ bp
  outputStart : bp+2*(m*d) ≤ dst
  descStart : dst+d ≤ desc
  descEnd : desc+5*(qs.length+1) ≤ data
  dataEnd : data+SlidePort.wordsUsed qs+k+2*(m*k) ≤ up

def Layout.cp {m d k qs} (l : Layout m d k qs) := l.up+2*(d*d)
def Layout.hp {m d k qs} (l : Layout m d k qs) := l.cp+2*(m*d)
def Layout.work {m d k qs} (l : Layout m d k qs) := l.hp+2*(m*k)
def Layout.rp {m d k qs} (l : Layout m d k qs) := l.desc+5*qs.length
def Layout.zp {m d k qs} (l : Layout m d k qs) := l.data+SlidePort.wordsUsed qs

/-- The layout is derived from the canonical input and the certified occurrence bound. -/
def canonical {m d} (o : Oracle) (a : SlidePort.Args m d) (fp : ℕ) (hf : 257<fp) :
    Layout m d a.k (C5.slide o a.basis a.k).calls where
  fp := fp
  bp := SlidePort.basisBase fp
  dst := SlidePort.outputBase fp m d
  desc := SlidePort.descBase fp m d
  data := SlidePort.dataBase fp a .shortVia
  up := SlidePort.scratchBase fp a .shortVia
  high := hf
  basisStart := le_rfl
  outputStart := by dsimp [SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase]; omega
  descStart := by unfold SlidePort.descBase; omega
  descEnd := by
    have n := (SlidePort.shape o a .shortVia).count
    change (shortVia o a.basis a.k).calls.length ≤ _ at n
    rw [model] at n
    simp only [List.length_append,List.length_cons,List.length_nil] at n
    unfold SlidePort.dataBase; omega
  dataEnd := by
    have n := SlidePort.data_fits (SlidePort.shape o a .shortVia)
    change SlidePort.wordsUsed (shortVia o a.basis a.k).calls ≤ _ at n
    rw [model,SlideDurable.used_append] at n
    simp only [SlidePort.wordsUsed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      SlideHistory.record] at n
    unfold SlidePort.scratchBase
    unfold SlidePort.wordsUsed
    rw [←Nat.mul_assoc]; omega

macro "short_layout" l:ident : tactic => `(tactic|
  (have := Layout.high $l; have := Layout.basisStart $l; have := Layout.outputStart $l; have := Layout.descStart $l;
   have := Layout.descEnd $l; have := Layout.dataEnd $l
   try simp only [Layout.cp,Layout.hp,Layout.work,Layout.rp,Layout.zp,SlideCalls.frameWords] at *
   omega))

def Layout.ask {m d k qs} (l : Layout m d k qs) : SlideAsk.Layout m k where
  fp := l.fp
  rp := l.rp
  dst := l.zp
  src := l.hp
  work := l.work
  high := l.high
  frameEnd := by short_layout l
  input := ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
  header := ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
  payload := ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
  order := by short_layout l
  apart := Or.inr (by short_layout l)

theorem Layout.prior {m d k qs} (l : Layout m d k qs) : SlideAsk.Prior l.ask qs l.desc l.data where
  descCursor := rfl
  dataCursor := rfl
  belowData := by change l.rp+5 ≤ l.data; short_layout l
  descriptors := ⟨⟨by change 257<l.desc; short_layout l,Or.inr (by change l.fp+96 ≤ l.desc; short_layout l)⟩,
    by change l.desc+5*qs.length ≤ l.work; short_layout l⟩
  payload := ⟨⟨by change 257<l.data; short_layout l,Or.inr (by change l.fp+96 ≤ l.data; short_layout l)⟩,
    by change l.data+SlidePort.wordsUsed qs ≤ l.work; short_layout l⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
