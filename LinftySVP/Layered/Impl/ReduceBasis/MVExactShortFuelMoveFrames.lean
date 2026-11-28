import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveData
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths
open private C5.primal_unit_all C5.dualMove_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open private Kern4.fee_bits from LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy
attribute [local irreducible] C5.moveAt C5.primal C5.dualMove C5.tidy C5.lll

theorem shortMoveFrames {m d i r past side} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (U : Change d) (v : ShortMoveSite w D U past i r side) :
    let outer := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ rm : SlideArena.OneRoom outer past r, let l := SlideArena.moveLayout outer past r side rm
      let M := C5.block (applyChange D U) i r
      let t := SlideMove.subRun (@basicMV) M side
      (∃ f, Top.PFrag w (seqs SlideMove.beforeTexts) (SlideMove.beforeArea l)
        (fun u => Known (SlideMove.initial l D U i side) u ∧ SlideDurable.Packed u past l.desc l.data)
        (fun u => Known (SlideMove.before l D U i side) u ∧ SlideDurable.Packed u past l.desc l.data) f) ∧
      ∃ f, Top.PRule w (seqs SlideMove.finishTexts) (SlideMove.afterArea l) (SlideMove.after l D U i side t)
        (SlideMove.exitWords l (moveAt (@basicMV) D U i r side)) f := by
  intro outer rm l M t
  let C := applyChange D U
  let e := embed (d := d) i t.out
  let z := combine U e
  let Y := applyChange D z
  let out := C5.tidy D z
  let S := (m+d+2)^161*(width D+2)
  have ws : ShortWordRoom m d S (w.env 0).width := shortWordRoom D large ad child w fit le_rfl (by decide : 161+17 ≤ 256)
  have maxWidth := shortMoveData D large ad U v
  simp only [shortMovePeak,max_le_iff] at maxWidth
  obtain ⟨wb,wc,wm,wu,wt,we,wz,wy,wo⟩ := maxWidth
  change width C ≤ S at wc
  change width M ≤ S at wm
  change width (intMatrixRat z) ≤ S at wz
  change width Y ≤ S at wy
  change width (intMatrixRat out.out) ≤ S at wo
  have rn := (Nat.le_add_left r i).trans v.inside
  obtain ⟨heap,off⟩ := shortCursorRoom D large ad child high past side rn w fit rm
  change l.work ≤ _ at off
  have cap : l.work+100*(m+d+2)^2 ≤ w.hi := by omega
  have sq := Nat.le_mul_self (m+d+2)
  rw [←pow_two] at sq
  have mh : m<w.hi := by omega
  have dh : d<w.hi := by omega
  have hdN := Nat.le_add_left d m
  obtain ⟨lim,limD,_,block⟩ := shortWorkspaceLimits cap (Nat.le_add_right m d) hdN (rn.trans hdN)
  have rank := fullColRank_mul_intMatrix D ad.independent U v.state.1
  have gs := Kern4.initial_gram_linear C rank ((Nat.mul_le_mul_left _ (Nat.add_le_add_right wc 2)).trans ws.gram)
  let price := SlideMove.widthArg D C M U
  have measure : price ≤ 5*S := by change width D+width C+width M+width (intMatrixRat U) ≤ _; omega
  have fees := ws.fee
  refine ⟨moveProjectP w l D U i side ad.positive mh dh v.inside (by omega) lim block S
    (entry_of_width D wb) (entry_of_width (intMatrixRat U) wu) ws.word ws.dot (entry_of_width C (wc.trans ws.word))
    rank gs.2 (measure.trans (by omega)) ((Kern4.fee_bits price).trans (by omega)),?_⟩
  have unit : IsUnit t.out.det := by
    cases side <;> first | exact C5.primal_unit_all .. | exact C5.dualMove_unit_all ..
  have uz := C5.combine_unit v.state.1 (C5.embed_unit i v.inside _ unit)
  have fullZ := fullColRank_mul_intMatrix D ad.independent z uz
  have updated : out.out=LLL.updated Y z := congrArg Run.out (SlideTidy.model D z)
  have cost : SlideTidy.costArg D z ≤ 4*S := by
    change width D+width Y+width (intMatrixRat z)+width (intMatrixRat (LLL.updated Y z)) ≤ _
    rw [←updated]; omega
  have wid := Kern4.tidyWidths₂_linear D z fullZ ((Nat.mul_le_mul_left _ (Nat.add_le_add_right cost 2)).trans ws.tidy)
  have limbs := Kern4.tidyRegsP₂ w D z l.work (by move_layout l) ad.independent uz ad.positive lim.le mh.le wid
  have hf : 257<l.fp := by move_layout l
  have fr : l.fp+96 ≤ l.work := by move_layout l
  let old := arithmeticFee price+t.localOps
  let pk := max price t.peak
  have eq := SlideMove.model (@basicMV) D U i r side
  have opEq : (moveAt (@basicMV) D U i r side).localOps=old+out.localOps := congrArg Run.localOps eq
  have pkEq : (moveAt (@basicMV) D U i r side).peak=max pk out.peak := congrArg Run.peak eq
  obtain ⟨_,em⟩ := embedMoveFrameP w U t.out l.fp l.work l.up l.vp l.wp i 3 6 7 20 21 S
    hf fr (by move_layout l) (by move_layout l) (by move_layout l) (Or.inl l.changeEnd) (Or.inr (by move_layout l))
    (Or.inr (by move_layout l)) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((Nat.le_add_right ..).trans_lt (v.inside.trans_lt dh)) (l.changeEnd.trans (by move_layout l))
    (show l.vp+2*(r*r) ≤ l.work by unfold SlideMove.Layout.work SlideMove.Layout.wp; omega)
    (show l.wp+2*(d*d) ≤ l.work from le_rfl) limD ad.positive dh (rn.trans_lt dh) wu we ws.word ws.dot
    (wt.trans ws.word) (wz.trans ws.word)
  obtain ⟨_,td⟩ := tidyMoveFrameP w D z l.fp l.work l.bp l.wp l.dst 21 old pk hf fr l.basisHigh
    (by move_layout l) (by move_layout l) (Or.inl l.basisEnd) (Or.inr (by move_layout l)) (Or.inl l.resultEnd)
    (by decide) (by move_layout l) (by move_layout l) (by move_layout l) lim mh dh limbs
    (plane_of_width _ (wb.trans ws.word)) (change_plane_of_width _ (wz.trans ws.word))
    (change_plane_of_width _ (wo.trans ws.word)) (opEq ▸ v.bill) (pkEq ▸ v.peak)
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceP em
  · move_num_reads l
  · exact Finset.subset_union_left
  apply Top.advanceP td
  · dsimp only [old,pk,price,z,e,t,M,C] at *; move_num_reads l
  · exact Finset.subset_union_right
  rw [eq]
  exact Top.finishP (by dsimp only [old,pk,price,out,z,e,t,M,C] at *; move_num_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
