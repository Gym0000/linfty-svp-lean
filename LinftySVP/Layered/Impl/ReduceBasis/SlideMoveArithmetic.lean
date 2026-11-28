import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def widthArg {m d n} (B C : Mat m d) (A : Mat m n) (U : Change d) := width B+width C+width A+width (intMatrixRat U)
def debitText := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideCalls.basisSize 0 1 18,
  SlideCalls.basisSize 0 7 19,SlideCalls.basisSize 1 1 3]
def meters {m d n hist} (l : Layout m d n hist) (B C : Mat m d) (A : Mat m n) (U : Change d) : List Meter :=
  [.matrix 0 1 2 l.bp B,.matrix 0 1 18 l.cp C,.matrix 0 7 19 l.ap A,.matrix 1 1 3 l.up (SlideWire.changeGrid U)]
def beforeTexts := [SlideMatrices.applyChange 0 1 2 3 18,SlideMatrices.blockMatrix 0 1 18 6 7 19,debitText]
def finishTexts := [SlideMatrices.embedCombine 1 3 6 7 20 21,SlideMatrices.tidy 0 1 2 21 10]
def beforeArea {m d n hist} (l : Layout m d n hist) :=
  applyArea l.product ∪ blockArea l.fp l.work m d n l.ap ∪ feeWrites l.fp
def afterArea {m d n hist} (l : Layout m d n hist) := productArea l.fp l.work d l.wp ∪ lllArea l.fp l.work m d l.dst
def before {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :=
  let C := C5.applyChange B U
  let A := C5.block C i n
  let w := widthArg B C A U
  [reg 3 l.fp,field l.fp 12 (arithmeticFee w),field l.fp 13 w,field l.fp 14 l.rp,
    field l.fp 15 l.zp,field l.fp 16 hist.length,basis l.ap A]++fixed l B U i dual++SlideShort.low.regs

theorem debit {m d n hist} (l : Layout m d n hist) (B C : Mat m d) (A : Mat m n) (U : Change d) :
    let xs := meters l B C A U
    Rule debitText (feeWrites l.fp) ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (widthArg B C A U)),field l.fp 13 (widthArg B C A U)] := by
  intro xs
  have hi : ∀ a∈xs, a.high := by
    intro a ha; simp only [xs,meters,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> dsimp only [Meter.high] <;> move_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; move_layout l
  have f := feeUniform xs l.fp 0 0 (by move_layout l) hi safe
  have tr : SlideWire.changeGrid U=(intMatrixRat U).transpose := rfl
  have eq : (xs.map Meter.amount).sum=widthArg B C A U := by simp [xs,meters,Meter.amount,widthArg,tr,LLL.transpose_width,Nat.add_assoc]
  dsimp only at f; rw [eq,Nat.zero_add,Nat.zero_max] at f; exact f

macro "move_num_bounds" l:ident : tactic => `(tactic|
  (try simp only [beforeArea,afterArea,applyArea,Layout.product,blockArea,feeWrites,meterWrites,productArea,lllArea,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   move_layout $l))
macro "move_num_reads" l:ident : tactic => `(tactic|
  (slide_read_sources
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
   all_goals move_num_bounds $l))
macro "move_buf" l:ident : tactic => `(tactic| (exact ⟨⟨by move_layout $l,Or.inr (by move_layout $l)⟩,by move_layout $l⟩))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· move_num_reads l); (· exact Finset.subset_union_right)))
theorem project {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :
    Rule (seqs beforeTexts) (beforeArea l) (initial l B U i dual) (before l B U i dual) := by
  let C := C5.applyChange B U
  let A := C5.block C i n
  apply beginRule
  apply advance (applyFrame l.product 0 1 2 3 18 (by decide) (by decide) (by decide) (by decide) (by decide) B U)
  · move_num_reads l
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply advance (blockFrame C l.fp l.work l.cp l.ap 0 1 18 6 7 19 i n (by move_layout l) (by move_layout l)
    (by move_buf l) (by move_buf l) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · move_num_reads l
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  stp advance (debit l B C A U)
  exact finishRule (by move_num_reads l)

def subRun {m n} (o : Oracle) (A : Mat m n) (dual : Bool) := if dual then C5.dualMove o A else C5.primal o A

theorem model {m d} (o : Oracle) (B : Mat m d) (U : Change d) (i n : ℕ) (dual : Bool) :
    let C := C5.applyChange B U
    let A := C5.block C i n
    let w := widthArg B C A U
    let v := subRun o A dual
    let z := C5.tidy B (combine U (embed i v.out))
    C5.moveAt o B U i n dual=⟨z.out,arithmeticFee w+v.localOps+z.localOps,v.calls,max (max w v.peak) z.peak⟩ := by
  cases dual <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,C5.moveAt,C5.ArithmeticProof.matRead,C5.arithmetic,Bind.bind,SlideHistory.tidy_calls,
    List.append_nil,List.nil_append,Nat.add_assoc,max_assoc,widthArg,subRun]

def after {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (v : Run (Change n)) :=
  let C := C5.applyChange B U
  let w := widthArg B C (C5.block C i n) U
  [reg 3 l.fp,field l.fp 12 (arithmeticFee w+v.localOps),field l.fp 13 (max w v.peak),
   field l.fp 14 (l.rp+5),field l.fp 15 (l.zp+n+2*(m*n)),field l.fp 16 (hist.length+1),change l.vp v.out]++fixed l B U i dual
def exitWords {m d n hist} (l : Layout m d n hist) (r : Run (Change d)) :=
  [reg 3 l.fp,field l.fp 12 r.localOps,field l.fp 13 r.peak,field l.fp 14 (l.rp+5),field l.fp 15 (l.zp+n+2*(m*n)),
    field l.fp 16 (hist.length+1),field l.fp 17 0,change l.dst r.out]

theorem finish {m d n hist} (o : Oracle) (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :
    let C := C5.applyChange B U
    let v := subRun o (C5.block C i n) dual
    Rule (seqs finishTexts) (afterArea l) (after l B U i dual v) (exitWords l (C5.moveAt o B U i n dual)) := by
  intro C v
  let w := widthArg B C (C5.block C i n) U
  let Z := combine U (embed i v.out)
  have high : 257<l.fp := by move_layout l
  have fe : l.fp+96 ≤ l.work := by move_layout l
  have ub : Buffer l.fp l.work l.up (2*(d*d)) := ⟨⟨by move_layout l,Or.inl l.changeEnd⟩,by move_layout l⟩
  have bb : Buffer l.fp l.work l.bp (2*(m*d)) := ⟨⟨l.basisHigh,Or.inl l.basisEnd⟩,by move_layout l⟩
  have db : Buffer l.fp l.work l.dst (2*(d*d)) := ⟨⟨by move_layout l,Or.inl l.resultEnd⟩,by move_layout l⟩
  rw [model]; unfold exitWords
  apply beginRule
  apply advance (embedFrame U v.out l.fp l.work l.up l.vp l.wp 1 3 6 7 20 21 i high fe ub
    (by move_buf l) (by move_buf l) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · move_num_reads l
  · exact Finset.subset_union_left
  stp advance (tidyFrame B Z l.fp l.work l.bp l.wp l.dst 0 1 2 21 10 (arithmeticFee w+v.localOps) (max w v.peak)
    high fe bb (by move_buf l) db (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact finishRule (by move_num_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
