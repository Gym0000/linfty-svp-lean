import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelDualData
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Dual
import LinftySVP.Layered.Impl.ReduceBasis.KernDualLast
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishCallers
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideDualMove KernDual Preprocessing FasterSVP.GDD26
open private KernDual.lllCaller from LinftySVP.Layered.Impl.ReduceBasis.KernDualLast
open private C5.primal_unit_all C5.return_unit_all C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
set_option maxHeartbeats 1700000

set_option hygiene false in local macro "dual_last_step " rule:term : tactic => `(tactic| (
  apply Top.advanceP $rule
  · dsimp only [p] at *; dual_last_reads l
  · intro i h; dsimp only [p] at *; dual_last_bounds l))

private theorem shortDualLastP {m d hist S} (w : Window) (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d hist)
    (ad : SlideOracleV2.Admissible B) (lim : lastTop l < w.hi) (mh : m<w.hi)
    (data : shortDualPeak o B ≤ S) (ws : ShortWordRoom m d S (w.env 0).width)
    (sq : ShortWordRoom d d S (w.env 0).width) (bill : (C5.dualMove o B).localOps.size ≤ (w.env 0).width)
    (spike : (C5.dualMove o B).peak.size ≤ (w.env 0).width) (kernel : LLLRegs w (lastInput o B) (work l)) :
    Top.PRule w (seqs lastTexts) (lastArea l) (after o B l) (exitWords l (C5.dualMove o B)) (lastFee o B l) := by
  let q := C5.primal o (reverseDual B)
  let V := returnDual q.out
  let C := C5.applyChange B V
  let t := C5.lll C
  let Z := combine V t.out
  let n := secondWidth C q.out V
  let old := arithmeticFee (firstWidth B)+q.localOps
  let pk := max (firstWidth B) q.peak
  let p := work l
  have hf : 257<l.fp := by dual_layout l
  have fe : l.fp+96 ≤ p := by dsimp [p]; dual_layout l
  have bbuf : Buffer l.fp p l.bp (2*(m*d)) := ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dsimp [p]; dual_layout l⟩
  have dbuf : Buffer l.fp p l.dst (2*(d*d)) := ⟨⟨by dual_layout l,Or.inl l.resultEnd⟩,by dsimp [p]; dual_layout l⟩
  have ubuf : Buffer l.fp p (Upos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have vbuf : Buffer l.fp p (Vpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have cbuf : Buffer l.fp p (Cpos l) (2*(m*d)) := by dsimp [p]; dual_buf l
  have wbuf : Buffer l.fp p (Wpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have zbuf : Buffer l.fp p (UVpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have h₁ : LLL.limit p m d ≤ lastTop l := le_max_left ..
  have h₂ : LLL.limit p d d ≤ lastTop l := le_max_right ..
  obtain ⟨bc,cu,uu⟩ := numericalRoom p d d
  have ratio : SizePass.limit p d d=LLL.uBase p d d := rfl
  have dh := ad.columns_le_rows.trans_lt mh
  have un : IsUnit q.out.det := C5.primal_unit_all _ _
  have zu : IsUnit Z.det := C5.combine_unit (C5.return_unit_all _ un) (C5.lll_unit _)
  have widths : width B ≤ S ∧ width (reverseDual B) ≤ S ∧ width (intMatrixRat q.out) ≤ S ∧
      width (intMatrixRat V) ≤ S ∧ width C ≤ S ∧ width (intMatrixRat t.out) ≤ S ∧ width (intMatrixRat Z) ≤ S ∧
      width (applyChange B Z) ≤ S ∧ width (intMatrixRat (LLL.updated (applyChange B Z) Z)) ≤ S := by
    simpa only [shortDualPeak,max_le_iff] using data
  obtain ⟨wb,_,wu,wv,wc,wt,wz,wa,wr⟩ := widths
  have ample := ws.fee
  have pass (M : ℕ) (a : M ≤ 4*S) : Kern4.passWords m d M ≤ (w.env 0).width :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right a 2)).trans ws.tidy
  have du := Kern4.dualWidths₂ (intMatrixRat q.out)
    (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit _ un).ne_zero)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (show width (intMatrixRat q.out) ≤ 4*S by omega) 2)).trans sq.tidy)
  have updated : (C5.tidy B Z).out=LLL.updated (applyChange B Z) Z := congrArg Run.out (SlideTidy.model B Z)
  have tidyData := Kern4.tidyWidths₂_linear B Z (fullColRank_mul_intMatrix _ ad.independent _ zu)
    (pass _ (by change width B+width (applyChange B Z)+width (intMatrixRat Z)+width (intMatrixRat (LLL.updated (applyChange B Z) Z)) ≤ 4*S; omega))
  have tidy := Kern4.tidyRegsP₂ w B Z p (by dsimp only [p]; dual_layout l) ad.independent zu ad.positive
    (h₁.trans lim.le) mh.le tidyData
  have amount : n ≤ (w.env 0).width := by change width C+width (intMatrixRat q.out)+width (intMatrixRat V) ≤ _; omega
  rw [SlideDualMove.model] at bill spike
  change (old+arithmeticFee n+t.localOps+(C5.tidy B Z).localOps).size ≤ _ at bill
  change (max (max (max pk n) t.peak) (C5.tidy B Z).peak).size ≤ _ at spike
  have small (a b : ℕ) (h : a ≤ b) := Nat.size_le_size h
  have debit := secondDebitP w l C q.out V old pk (by omega) mh dh amount
    ((small _ _ (by omega : pk ≤ max (max (max pk n) t.peak) (C5.tidy B Z).peak)).trans spike)
    ((small _ _ (by omega : old+arithmeticFee n ≤ old+arithmeticFee n+t.localOps+(C5.tidy B Z).localOps)).trans bill)
  obtain ⟨_,lll⟩ := KernDual.lllCaller w C l.fp p (Cpos l) (Wpos l) (old+arithmeticFee n) (max pk n) hf fe cbuf wbuf
    (h₁.trans_lt lim) mh dh kernel (C5.Widths.entry_of_width C (wc.trans ws.word))
    (C5.Widths.entry_of_width (intMatrixRat t.out) (wt.trans ws.word))
    ((small _ _ (Nat.le_add_right _ _)).trans bill) ((small _ _ (le_max_left ..)).trans spike)
  obtain ⟨_,finalTidy⟩ := ShortPage.tidyMoveFrameP w B Z l.fp p l.bp (UVpos l) l.dst 23
    (old+arithmeticFee n+t.localOps) (max (max pk n) t.peak) hf fe bbuf.1.1 zbuf.1.1 dbuf.1.1
    bbuf.1.2 zbuf.1.2 dbuf.1.2 (by decide) bbuf.2 zbuf.2 dbuf.2 (h₁.trans_lt lim) mh dh tidy
    (C5.Widths.plane_of_width _ (wb.trans ws.word)) (C5.Widths.change_plane_of_width _ (wz.trans ws.word))
    (C5.Widths.change_plane_of_width _ (updated ▸ wr.trans ws.word)) bill spike
  apply reprice (finishPaidV2 o B l ad)
  rw [model]; unfold exitWords
  apply Top.beginP
  dual_last_step (returnP w q.out l.fp p (Upos l) (Vpos l) hf fe ubuf vbuf un (h₂.trans_lt lim) dh du)
  dual_last_step (Kern.applyFramePublic w (product l) 2 20 21 (by decide) (by decide) (by decide) B V S
    ad.positive (C5.Widths.entry_of_width B wb) (C5.Widths.entry_of_width _ wv) ws.word ws.dot
    (C5.Widths.entry_of_width C (wc.trans ws.word)) (h₁.trans_lt lim) mh dh)
  dual_last_step debit
  dual_last_step lll
  dual_last_step (combineP w V t.out l.fp p (Vpos l) (Wpos l) (UVpos l) hf fe vbuf wbuf zbuf ad.positive dh
    (h₂.trans_lt lim) (C5.Widths.entry_of_width _ wv) (C5.Widths.entry_of_width _ wt) ws.word ws.dot
    (C5.Widths.entry_of_width _ (wz.trans ws.word)))
  dual_last_step finalTidy
  exact Top.finishP (by dsimp only [p] at *; dual_last_reads l)

theorem shortDualLast {m d hist S} (w : Window) (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d hist)
    (ad : SlideOracleV2.Admissible B) (lim : lastTop l < w.hi) (mh : m<w.hi)
    (data : shortDualPeak o B ≤ S) (ws : ShortWordRoom m d S (w.env 0).width)
    (sq : ShortWordRoom d d S (w.env 0).width) (bill : (C5.dualMove o B).localOps.size ≤ (w.env 0).width)
    (spike : (C5.dualMove o B).peak.size ≤ (w.env 0).width) (kernel : LLLRegs w (lastInput o B) (work l)) :
    let q := C5.primal o (reverseDual B)
    Top.PFrag w (seqs lastTexts) (lastArea l)
      (fun u => SlideMemory.Known (after o B l) u ∧ SlideDurable.Packed u (hist++q.calls) l.desc l.data)
      (SlideSingle.returned l (C5.dualMove o B)) (SlideBudget.actual (finish o B l)) := by
  intro q
  have paid := (SlideBudget.paid_iff (finish o B l) _).mpr le_rfl
  apply (reprice paid (shortDualLastP w o B l ad lim mh data ws sq bill spike kernel)).weaken (fun _ h => h.1) _ (fun _ h => h) le_rfl
  intro u v h fr out
  have calls : (C5.dualMove o B).calls=q.calls := by rw [model]
  refine ⟨out,?_⟩
  rw [calls]
  apply SlideDurable.keep fr _ h.2
  intro i hi
  have len : (hist++q.calls).length=hist.length+1 := by simp [q,SlideHistory.primal_calls]
  have amount : SlidePort.wordsUsed (hist++q.calls)=SlidePort.wordsUsed hist+d+2*(m*d) := by
    rw [SlideDurable.used_append]; simp [q,SlideHistory.primal_calls,SlideHistory.record,SlidePort.wordsUsed,Nat.add_assoc,Nat.mul_assoc]
  simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,amount] at hi
  dual_last_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
