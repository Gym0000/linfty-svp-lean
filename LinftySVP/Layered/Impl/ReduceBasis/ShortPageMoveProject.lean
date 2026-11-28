import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePrefix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideMove
open FasterSVP.GDD26 Preprocessing

private theorem matrixFits {m d fp ms ds ps p} (w : Window) (B : Mat m d) (amount : width B ≤ (w.env 0).width)
    (hp : 257<p) (sm : fp+ms<w.hi) (sd : fp+ds<w.hi) (sp : fp+ps<w.hi) (hm : m<w.hi) (hd : d<w.hi)
    (ptr : p<w.hi) (endp : p+2*(m*d)≤w.hi) : InstallWindow.MeterFits w fp (.matrix ms ds ps p B) :=
  ⟨hp,sm,sd,sp,hm,hd,ptr,endp,(Nat.size_le.mpr Nat.lt_two_pow_self).trans amount,C5.Widths.entry_of_width B amount⟩

private theorem moveDebitP {m d n hist} (w : Window) (l : SlideMove.Layout m d n hist)
    (B C : Mat m d) (A : Mat m n) (U : Change d) (top : l.work<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hn : n<w.hi)
    (ww : SlideMove.widthArg B C A U ≤ (w.env 0).width) (fee : (arithmeticFee (SlideMove.widthArg B C A U)).size ≤ (w.env 0).width) :
    let xs := SlideMove.meters l B C A U
    Top.PRule w SlideMove.debitText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (SlideMove.widthArg B C A U)),field l.fp 13 (SlideMove.widthArg B C A U)]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have tr : SlideWire.changeGrid U=(intMatrixRat U).transpose := rfl
  have sum : (xs.map Meter.amount).sum=SlideMove.widthArg B C A U := by
    simp [xs,SlideMove.meters,Meter.amount,SlideMove.widthArg,tr,LLL.transpose_width,Nat.add_assoc]
  have fits : ∀ x∈xs, InstallWindow.MeterFits w l.fp x := by
    intro x hit
    have amount : x.amount ≤ (w.env 0).width := (List.single_le_sum (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem hit) : x.amount ≤ (xs.map Meter.amount).sum).trans (sum ▸ ww)
    simp only [xs,SlideMove.meters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> apply matrixFits w _ amount <;> move_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,SlideMove.meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; move_layout l
  have go := InstallWindow.meterFeeP w xs l.fp (by move_layout l) (by move_layout l) fits safe
    (by rw [sum]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ww) (by rw [sum]; exact fee)
  rw [sum] at go
  exact go

theorem moveProjectP {m d n hist} (w : Window) (l : SlideMove.Layout m d n hist)
    (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (pos : 0<d)
    (mh : m<w.hi) (dh : d<w.hi) (inside : i+n ≤ d) (twice : 2*n ≤ w.hi)
    (lll : LLL.limit l.work m d < w.hi) (block : SlideBlock.limit l.work m d n < w.hi)
    (W : ℕ) (bw : ∀ i j, Rational.Width (B i j) W) (uw : ∀ i j, Rational.Width (U i j : ℚ) W)
    (wW : W ≤ (w.env 0).width) (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (cW : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width)
    (full : FullColRank (applyChange B U)) (wd : Kern.Widths m (gramData (applyChange B U)) (w.env 0).width)
    (width : SlideMove.widthArg B (applyChange B U) (C5.block (applyChange B U) i n) U ≤ (w.env 0).width)
    (bill : (arithmeticFee (SlideMove.widthArg B (applyChange B U) (C5.block (applyChange B U) i n) U)).size ≤ (w.env 0).width) :
    ∃ f, Top.PFrag w (seqs beforeTexts) (beforeArea l)
      (fun u => SlideMemory.Known (SlideMove.initial l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data) f := by
  let C := applyChange B U
  let A := C5.block C i n
  have address : l.work<w.hi := by
    have h := lll
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
      Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at h
    omega
  have path : ∃ f, Top.PRule w (seqs beforeTexts) (beforeArea l) (SlideMove.initial l B U i dual) (before l B U i dual) f := by
    eapply Exists.intro
    apply Top.beginP
    apply Top.advanceP (Kern.applyFramePublic w l.product 2 3 18 (by decide) (by decide) (by decide) B U W pos
      bw uw wW dot cW lll mh dh)
    · move_num_reads l
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    apply Top.advanceP (Kern.blockFrameGram w C l.fp l.work l.cp l.ap 18 6 7 19 i n _
      (by move_layout l) (by move_layout l) (by move_buf l) (by move_buf l) (by decide) (by decide) (by decide)
      (by decide) wd (gram_operands C full) block (by omega) twice mh dh)
    · move_num_reads l
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    apply Top.advanceP (moveDebitP w l B C A U address mh dh (by omega) width bill)
    · move_num_reads l
    · exact Finset.subset_union_right
    exact Top.finishP (by move_num_reads l)
  obtain ⟨f,run⟩ := path
  refine ⟨f,run.weaken (fun _ h => h.1) ?_ (fun _ => id) le_rfl⟩
  intro u v hu fr out
  refine ⟨out,SlideDurable.keep fr ?_ hu.2⟩
  intro j hj
  simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hj
  move_num_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
