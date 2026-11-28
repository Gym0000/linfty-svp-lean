import LinftySVP.Layered.Impl.ReduceBasis.SlidePrimalFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
private theorem debitPaid {m d n hist} (l : Layout m d n hist) (B C : Mat m d) (A : Mat m n) (U : Change d) :
    let xs := meters l B C A U
    PaidRule debitText (feeWrites l.fp) ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (widthArg B C A U)),field l.fp 13 (widthArg B C A U)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have hi : ∀ a∈xs, a.high := by
    intro a ha; simp only [xs,meters,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> dsimp only [Meter.high] <;> move_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; move_layout l
  have f := paidFee xs l.fp 0 0 (by move_layout l) hi safe
  have tr : SlideWire.changeGrid U=(intMatrixRat U).transpose := rfl
  have eq : (xs.map Meter.amount).sum=widthArg B C A U := by simp [xs,meters,Meter.amount,widthArg,tr,LLL.transpose_width,Nat.add_assoc]
  dsimp only at f; rw [eq,Nat.zero_add,Nat.zero_max] at f; exact f

def prefixFee {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) :=
  let C := C5.applyChange B U
  let A := C5.block C i n
  applyFee m d (width B+width (intMatrixRat U))+(SlideShort.blockFee C n+
    (4+(((meters l B C A U).map Meter.timeBound).sum+29)+0))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· move_num_reads l); (· exact Finset.subset_union_right)))
theorem projectPaid {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (rank : FullColRank (C5.applyChange B U)) :
    PaidRule (seqs beforeTexts) (beforeArea l) (initial l B U i dual) (before l B U i dual) (prefixFee l B U i) := by
  let C := C5.applyChange B U
  let A := C5.block C i n
  apply startPaid
  apply advancePaid (paidApplyFrame l.product 0 1 2 3 18 (by decide) (by decide) (by decide) (by decide) (by decide) B U)
  · move_num_reads l
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply advancePaid (SlideShort.blockPaid C l.fp l.work l.cp l.ap 18 6 7 19 i n (by move_layout l) (by move_layout l)
    (by move_buf l) (by move_buf l) (by decide) (by decide) (by decide) (by decide) rank)
  · move_num_reads l
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  stp advancePaid (debitPaid l B C A U)
  exact finishPaid (by move_num_reads l)

theorem finishPaidV2 {m d n hist} (o : Oracle) (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (full : FullColRank B)
    (unit : IsUnit (combine U (embed i (subRun o (C5.block (C5.applyChange B U) i n) dual).out)).det) :
    let C := C5.applyChange B U
    let v := subRun o (C5.block C i n) dual
    PaidRule (seqs finishTexts) (afterArea l) (after l B U i dual v) (exitWords l (C5.moveAt o B U i n dual))
      (embedFee d (width (intMatrixRat U)+width (intMatrixRat (embed (d := d) i v.out)))+(tidyFrameFee B (combine U (embed i v.out))+0)) := by
  intro C v
  let w := widthArg B C (C5.block C i n) U
  let Z := combine U (embed i v.out)
  have high : 257<l.fp := by move_layout l
  have fe : l.fp+96 ≤ l.work := by move_layout l
  have ub : Buffer l.fp l.work l.up (2*(d*d)) := ⟨⟨by move_layout l,Or.inl l.changeEnd⟩,by move_layout l⟩
  have bb : Buffer l.fp l.work l.bp (2*(m*d)) := ⟨⟨l.basisHigh,Or.inl l.basisEnd⟩,by move_layout l⟩
  have db : Buffer l.fp l.work l.dst (2*(d*d)) := ⟨⟨by move_layout l,Or.inl l.resultEnd⟩,by move_layout l⟩
  rw [model]; unfold exitWords
  apply startPaid
  apply advancePaid (paidEmbedFrame U v.out l.fp l.work l.up l.vp l.wp 1 3 6 7 20 21 i high fe ub
    (by move_buf l) (by move_buf l) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · move_num_reads l
  · exact Finset.subset_union_left
  stp advancePaid (tidyFramePaid B Z full unit l.fp l.work l.bp l.wp l.dst 0 1 2 21 10 (arithmeticFee w+v.localOps) (max w v.peak)
    high fe bb (by move_buf l) db (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact finishPaid (by move_num_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
