import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellLayout
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellChild
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRoomV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

private theorem canonicalIn {m d} (w : Window) (D : Mat m d) (fp cur src : ℕ) (hf : 257 < fp)
    (fe : fp+96 ≤ cur) (buf : Buffer fp cur src (2*(m*d))) (ad : SlideOracleV2.Admissible D)
    (mh : m < w.hi) (dh : d < w.hi) (lim : Gram.limit cur m d < w.hi)
    (top : SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia < w.hi)
    (word : shortWords m d (width D)≤(w.env 0).width) :
    Top.PRule w (code ConditionProgram.canonicalLayout) (volumeWrites fp cur m d ∪ layoutWrites fp)
      (canonicalInputs D fp cur src) (childLayoutFields D fp (cur+7)) (SlideGram.frameSteps D (half d)+157) := by
  let k := half d
  let x := m+d+2
  have price : 2*SlideVolume.volumeWidth D+1 ≤ shortWords m d (width D) := by
    apply (le_trans _ (Nat.mul_le_mul_right (width D+2) (Nat.pow_le_pow_right (show 0 < x by omega) (by decide : 5≤256))))
    dsimp only [SlideVolume.volumeWidth,x]
    ring_nf; omega
  have vw := price.trans word
  have g := short_gram_widths D
  have wd : Kern.Widths m (ShortPage.gramData D) (w.env 0).width :=
    ⟨g.one,g.le.trans word,g.bin.trans word,g.dot.trans word,g.rnd.trans word⟩
  have ro : SlideHistory.rounds D k < w.hi := by
    have slots := (ConditionProgram.half_slots D).1
    dsimp only [SlidePort.scratchBase,SlidePort.dataBase] at top
    dsimp only [k]; omega
  let volume := shellVolumeIn w D fp cur src k hf fe buf ad (by dsimp [k,half]; omega) lim mh dh wd
    (ShortPage.gram_operands D ad.independent) vw ro (C5.Widths.plane_of_width D (by (unfold SlideVolume.volumeWidth at vw; omega)))
  change Top.PRule w (.seq (code (SlideMatrices.volume 0 55 20 5 69 71)) (code (seqs layoutParts))) _ _ _ _
  apply Top.beginP
  apply Top.advanceP volume
  · unfold canonicalInputs; slide_read_sources
  · exact Finset.subset_union_left
  apply Top.lastP (shellLayoutIn w D fp cur hf fe mh dh top)
  · unfold layoutArgs canonicalInputs; slide_read_sources
    all_goals apply (park_scalar ..).mpr; simp [volumeWrites,numericalBank,RegisterBounds.holes,Face.bankArea]; omega
  · exact Finset.subset_union_right
  · exact fun _ h => Or.inl h

/-- Both pieces of the large opening execute before the short child is entered at cur+7. -/
theorem shell_large_prepare {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j < d) (large : 4 ≤ d-j) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let cur := visitWork p B j
    let D := visitDual B j
    let src := (visitPlanesAt p B j).dual
    ExecutesIn w (.seq (code ConditionProgram.canonicalLayout) (code ConditionProgram.prepareChild))
      (Known (longArgs D fp cur src (visitOldOps B j) (visitOldPeak B j) (visitSaved fp))) := by
  intro fp cur D src
  let r := d-j
  have hf : 257 < fp := by dsimp only [fp]; omega
  have frame := visit_frame_room p B hp ad hj
  have fresh : fp+96 ≤ cur := frame.1.trans ((Nat.le_add_right ..).trans frame.2.1)
  have space := reserve_visit_work_room p B ad hp hj
  have reserved := reserve_chunk_stop p B ad hp hj
  have no : ¬ d-j<4 := by omega
  simp only [visitChunk,no,ite_false] at reserved
  have top₀ : reserveTop p B ≤ w.hi := fit.1
  have top : SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia < w.hi := by
    apply lt_of_lt_of_le _ top₀
    change SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia ≤ cur+2*_ at reserved
    change cur+9*_ ≤ reserveTop p B at space
    omega
  have limits := visitKernelRoom p B hp ad hj (Or.inl rfl) (Nat.le_add_right m d)
    ((Nat.sub_le d j).trans (Nat.le_add_left d m)) (Nat.zero_le _)
  have lim : Gram.limit cur m r < w.hi := by
    have less : LLL.limit cur m r < w.hi := limits.1.trans_le fit.1
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at less
    omega
  have sh := (reserve_short_budget₂ p B ad hp hj).fits fit
  have word : shortWords m r (width D)+_+2≤(w.env 0).width := sh.2
  have intrinsic : shortWords m r (width D)≤(w.env 0).width := by omega
  have width : C5.width D ≤ shortWords m r (width D) := by
    exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have words := C5.Widths.plane_of_width D (width.trans intrinsic)
  have mprod := Nat.le_mul_of_pos_right m (ad.positive)
  have high : m < w.hi := by dsimp only [fp] at fresh; rw [Nat.mul_assoc] at fresh; omega
  have dB : r < w.hi := (Nat.sub_le ..).trans_lt (frame.2.2.2.trans_le fit.1)
  obtain ⟨⟨sh,sf⟩,se⟩ : Buffer fp cur src (2*(m*r)) := visit_buffer p B hp hj
  dsimp only [SlideCalls.frameWords,r] at sf se
  intro u h
  have t := (known_append ..).mp ((known_append ..).mp h).1
  obtain ⟨v,k,left,_,fr,out⟩ := canonicalIn w D fp cur src hf fresh ⟨⟨sh,sf⟩,se⟩ (visit_admissible B ad hj) high dB lim top intrinsic u t.1
  have initial : Journal.At (.entry (longArgs D fp cur src (visitOldOps B j) (visitOldPeak B j) (visitSaved fp))) u :=
    fun x hit => known_of_mem h hit
  have mid : Known (childPrepareArgs D fp cur src (visitSaved fp)) v := by
    apply Journal.read (Journal.record initial fr out)
    simp only [childPrepareArgs,longArgs,canonicalInputs,savedRegisters,childLayoutFields,List.cons_append,List.nil_append]
    slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; simp [volumeWrites,layoutWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
      | (apply park_plane; intro i lo hi; simp [volumeWrites,layoutWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
  obtain ⟨z,l,right⟩ := shellChildPrepare w D fp cur src hf fresh ⟨⟨sh,sf⟩,se⟩ high dB top words v mid
  exact ⟨z,k+l,left.seq right⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
