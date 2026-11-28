import LinftySVP.Layered.Impl.ReduceBasis.KernDualDebit
import LinftySVP.Layered.Impl.ReduceBasis.KernDualProduct
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLFinal

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideDualMove Preprocessing FasterSVP.GDD26
open private C5.primal_unit_all C5.return_unit_all C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

/-- Register contract provided by the LLL lane on the actual transformed matrix. -/
abbrev LLLRegs (w : Window) {m d} (C : Mat m d) (p : ℕ) :=
  Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p C]
    [reg 194 (LLL.uBase p m d),reg 216 (C5.lll C).localOps,reg 217 (C5.lll C).peak,
      change (LLL.uBase p m d) (C5.lll C).out] (C5.lll C).work

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_lll_reads); (· intro i hi; slide_lll_bounds)))
private theorem lllCaller {m d} (w : Window) (C : Mat m d) (fp p src dst old pk : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (a : Buffer fp p src (2*(m*d))) (b : Buffer fp p dst (2*(d*d))) (lim : LLL.limit p m d < w.hi)
    (mh : m<w.hi) (dh : d<w.hi) (kernel : LLLRegs w C p)
    (wc : ∀ i j, Rational.Width (C i j) (w.env 0).width)
    (wu : ∀ i j, Rational.Width ((C5.lll C).out i j : ℚ) (w.env 0).width)
    (bill : (old+(C5.lll C).localOps).size ≤ (w.env 0).width) (peak : (max pk (C5.lll C).peak).size ≤ (w.env 0).width) :
    let r := C5.lll C
    ∃ f, Top.PRule w (SlideMatrices.lll 0 1 21 22) (lllArea fp p m d dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 21 src,field fp 22 dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis src C]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] f := by
  intro r
  obtain ⟨⟨sh,sf⟩,se⟩ := a
  obtain ⟨⟨oh,ofr⟩,oe⟩ := b
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at ofr
  let up := LLL.uBase p m d
  obtain ⟨base,be,ue⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at be
  change up+2*(d*d) ≤ LLL.limit p m d at ue
  eapply Exists.intro
  apply Top.beginP
  adv (copyP w C fp 0 1 21 11 src p hf sh (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr se) mh dh
    (by omega) (by omega) (by omega) (by omega) wc)
  adv (Kern.basicRegsP w fp m d p hf (by omega) mh dh (by omega))
  adv kernel
  adv (Top.storeP w fp 42 up 194 (by decide) hf (by omega) (by omega))
  adv (ShortPage.collectP w fp old pk r.localOps r.peak hf (by omega) bill peak)
  adv (copyP w (SlideWire.changeGrid r.out) fp 1 1 42 22 up dst hf (by omega) oh (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)) dh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => wu j i))
  exact Top.finishP (by slide_lll_reads)

/-- Widths of the actual intermediate matrices and the two published ledger words. -/
structure FinishWidths {m d} (B : Mat m d) (U V : Change d) (C : Mat m d) (t : Run (Change d))
    (Z : Change d) (old pk X : ℕ) : Prop where
  returned : ∃ W, DualWidths (intMatrixRat U) W X
  applyDot : 1+d*(2*(width B+width (intMatrixRat V))+1) ≤ X
  measurement : secondWidth C U V ≤ X
  combineDot : 1+d*(2*(width (intMatrixRat V)+width (intMatrixRat t.out))+1) ≤ X
  tidy : TidyWidths B Z X
  ledger : (old+arithmeticFee (secondWidth C U V)+t.localOps+(C5.tidy B Z).localOps).size ≤ X
  peak : (max (max (max pk (secondWidth C U V)) t.peak) (C5.tidy B Z).peak).size ≤ X

abbrev LastWidths {m d} (o : Oracle) (B : Mat m d) (X : ℕ) :=
  let q := C5.primal o (reverseDual B)
  let V := returnDual q.out
  let C := C5.applyChange B V
  let t := C5.lll C
  FinishWidths B q.out V C t (combine V t.out) (arithmeticFee (firstWidth B)+q.localOps) (max (firstWidth B) q.peak) X

abbrev lastInput {m d} (o : Oracle) (B : Mat m d) := C5.applyChange B (returnDual (C5.primal o (reverseDual B)).out)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [p] at *; dual_last_reads l); (· intro i hi; dsimp only [p] at *; dual_last_bounds l)))
set_option maxHeartbeats 1600000 in
theorem lastP {m d hist} (w : Window) (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d hist)
    (ad : SlideOracleV2.Admissible B) (lim : lastTop l < w.hi) (mh : m<w.hi)
    (D : LastWidths o B (w.env 0).width) (kernel : LLLRegs w (lastInput o B) (work l)) :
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
  change FinishWidths B q.out V C t Z old pk (w.env 0).width at D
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
  obtain ⟨_,du⟩ := D.returned
  have wx {W : ℕ} (h : 1+d*(2*W+1) ≤ (w.env 0).width) : W ≤ (w.env 0).width := by
    have := Nat.le_mul_of_pos_left (2*W+1) ad.positive
    omega
  have wc := D.measurement
  dsimp only [secondWidth] at wc
  have dc := wx D.combineDot
  have zc := D.tidy.total
  dsimp only [SlideTidy.costArg] at zc
  have led := D.ledger
  have peak := D.peak
  have small (a b : ℕ) (h : a ≤ b) := Nat.size_le_size h
  have debit := secondDebitP w l C q.out V old pk (by omega) mh dh D.measurement
    ((small _ _ (by omega : pk ≤ max (max (max pk n) t.peak) (C5.tidy B Z).peak)).trans peak)
    ((small _ _ (by omega : old+arithmeticFee n ≤ old+arithmeticFee n+t.localOps+(C5.tidy B Z).localOps)).trans led)
  obtain ⟨_,lll⟩ := lllCaller w C l.fp p (Cpos l) (Wpos l) (old+arithmeticFee n) (max pk n) hf fe cbuf wbuf
    (h₁.trans_lt lim) mh dh kernel (fun i j => SlideArrayCost.widthAt C i j (by omega))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat t.out) i j (by omega))
    ((small _ _ (Nat.le_add_right _ _)).trans led) ((small _ _ (le_max_left ..)).trans peak)
  apply reprice (finishPaidV2 o B l ad)
  rw [model]; unfold exitWords
  apply Top.beginP
  apply Top.advanceP (returnP w q.out l.fp p (Upos l) (Vpos l) hf fe ubuf vbuf un (h₂.trans_lt lim) dh du)
  · dual_last_reads l
  · intro i hi; dsimp only [p] at *; dual_last_bounds l
  adv₂ (Kern.applyFramePublic w (product l) 2 20 21 (by decide) (by decide) (by decide) B V
    _ ad.positive (fun i j => SlideArrayCost.widthAt B i j (Nat.le_add_right ..))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat V) i j (Nat.le_add_left ..)) (wx D.applyDot) D.applyDot
    (fun i j => SlideArrayCost.widthAt C i j (by omega)) (h₁.trans_lt lim) mh dh)
  adv₂ debit
  adv₂ lll
  adv₂ (combineP w V t.out l.fp p (Vpos l) (Wpos l) (UVpos l) hf fe vbuf wbuf zbuf ad.positive dh
    (h₂.trans_lt lim) (fun i j => SlideArrayCost.widthAt (intMatrixRat V) i j (Nat.le_add_right ..))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat t.out) i j (Nat.le_add_left ..)) dc D.combineDot
    (fun i j => SlideArrayCost.widthAt (intMatrixRat Z) i j (by omega)))
  adv₂ (tidyP w B Z l.fp p l.bp (UVpos l) l.dst (old+arithmeticFee n+t.localOps) (max (max pk n) t.peak)
    hf fe bbuf zbuf dbuf ad.independent zu ad.positive (h₁.trans_lt lim) mh dh D.tidy led peak)
  exact Top.finishP (by dsimp only [p] at *; dual_last_reads l)

theorem lastPackedP {m d hist} (w : Window) (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d hist)
    (ad : SlideOracleV2.Admissible B) (lim : lastTop l < w.hi) (mh : m<w.hi)
    (D : LastWidths o B (w.env 0).width) (kernel : LLLRegs w (lastInput o B) (work l)) :
    let q := C5.primal o (reverseDual B)
    Top.PFrag w (seqs lastTexts) (lastArea l)
      (fun u => SlideMemory.Known (after o B l) u ∧ SlideDurable.Packed u (hist++q.calls) l.desc l.data)
      (SlideSingle.returned l (C5.dualMove o B)) (SlideBudget.actual (finish o B l)) := by
  intro q
  have paid := (SlideBudget.paid_iff (finish o B l) _).mpr le_rfl
  apply (reprice paid (lastP w o B l ad lim mh D kernel)).weaken (fun _ h => h.1) _ (fun _ h => h) le_rfl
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

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
