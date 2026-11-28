import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallOperandsV7
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallDense
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallMeter
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishCallers
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishCallers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths SlidePlacedInstall ShortPage
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded measureArg tailBasis finalChange)
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide
set_option maxHeartbeats 1800000

private theorem operandRoom {x k M W X : ℕ} (dim : k+1≤x) (one : 1≤W) (fit : W≤M)
    (bound : x*(4*M+4)≤X) : Kern.Widths k W X := by
  have mul := Nat.mul_le_mul dim (show 4*W+4≤4*M+4 by omega)
  have dot := Nat.mul_le_mul_left k (show 2*W+1≤4*W+4 by omega)
  rw [Nat.add_mul,Nat.one_mul] at mul
  exact ⟨one,by omega,by omega,by omega,by omega⟩

set_option hygiene false in local macro "pib" : tactic => `(tactic| (dsimp only [p,cp,m,d] at *; placed_install_bounds l))
set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [p,cp,m,d] at *; placed_kernel_reads l); (· intro i h; dsimp only [p,cp,m,d] at *; placed_kernel_bounds l)))

/-- Source-window safety of the native install with the caller's three
borrowed planes. All layout parameters precede the dirty entry memory. -/
theorem visitPlacedInstallSource {M Rk} (w : Window) (l : SlidePlacedInstall.Layout M Rk)
    (a : SlidePort.Args M Rk) (rp wp cnt : ℕ) (ad : SlideOracleV2.Admissible a.basis)
    (room : SlideInstall.ceiling l.work M Rk<w.hi)
    (words : (M+Rk+2)*(4*visitInnerOperands a+4)≤(w.env 0).width)
    (bill : (C5.install a.basis a.coeff).localOps.size≤(w.env 0).width)
    (pk : (C5.install a.basis a.coeff).peak.size≤(w.env 0).width)
    (inner : InstallWindow.TailRegs w l.work (tailBasis a))
    (tidy : let t := C5.tidy a.basis (finalChange a)
      Top.PRule w SlideTidy.code (LLL.owned l.work M Rk) (copiedOperands a.basis (finalChange a) l.work)
        [reg 216 t.localOps,reg 217 t.peak,change (LLL.uBase l.work M Rk) t.out] (SlideTidy.tidyFee a.basis (finalChange a))) :
    InstallWindow.Safety w SlideProgram.install (Known (inputs l a rp wp cnt)) := by
  let cp := l.base
  let p := l.work
  let m := M
  let d := Rk
  let B := a.basis
  let U := C5.completion a.coeff
  let A := SlideInstall.shifted a
  let T := tailBasis a
  let t := C5.lll T
  let E := embed (d := d) 1 t.out
  let Z := finalChange a
  let z := C5.tidy B Z
  let n := measureArg a
  let W := visitInnerOperands a
  have dp : 0<d := ad.positive
  obtain ⟨lim,limT,limD,blk⟩ : LLL.limit p m d < w.hi ∧ LLL.limit p m (d-1) < w.hi ∧
      LLL.limit p d d < w.hi ∧ SlideBlock.limit p m d (d-1) < w.hi := by
    simpa only [SlideInstall.ceiling,max_lt_iff] using room
  have raw := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at raw
  have top : l.work<w.hi := by change p<w.hi; omega
  have ⟨bw,uw,hw,tw,vw,zw,mw⟩ : width B≤W ∧ width (intMatrixRat U)≤W ∧ width A≤W ∧ width T≤W ∧
      width (intMatrixRat t.out)≤W ∧ width (intMatrixRat Z)≤W ∧ n≤W := by
    dsimp only [B,U,A,T,t,Z,n,W,visitInnerOperands,measureArg,SlideInstall.installed]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  have result : width (intMatrixRat z.out)≤W := by
    dsimp only [z]; rw [SlideTidy.model]
    change width (intMatrixRat (LLL.updated (applyChange B Z) Z))≤W
    dsimp only [W,Z,B,visitInnerOperands,SlideTidy.costArg]; omega
  have baseOne : 1≤width B := by unfold C5.width; omega
  have denom := operandRoom (k := d) (show d+1≤ M+Rk+2 by dsimp only [d]; omega) (baseOne.trans bw) le_rfl words
  have gr := operandRoom (k := m) (show m+1≤ M+Rk+2 by dsimp only [m]; omega)
    (show 1≤ShortPage.gramData A by unfold ShortPage.gramData; omega)
    (show ShortPage.gramData A≤W by dsimp only [A,W,visitInnerOperands]; omega) words
  have magW : (Completion.magnitude a.coeff).size≤W :=
    (Completion.magnitude_size a.coeff).trans (by dsimp only [W,visitInnerOperands,measureArg]; omega)
  have completion : Completion.requiredWidth d (Completion.magnitude a.coeff) ≤ (w.env 0).width := by
    have dbl := Nat.mul_le_mul (show d+1≤ M+Rk+2 by dsimp only [d]; omega) (show 4*(Completion.magnitude a.coeff).size+4≤4*W+4 by omega)
    have less := Nat.mul_le_mul_left d (show (Completion.magnitude a.coeff).size+1≤4*(Completion.magnitude a.coeff).size+4 by omega)
    rw [Nat.add_mul,Nat.one_mul] at dbl
    change (M+Rk+2)*(4*W+4)≤_ at words
    unfold Completion.requiredWidth
    omega
  rw [SlideInstall.install_model a] at bill pk
  change (arithmeticFee n+t.localOps+z.localOps).size ≤ _ at bill
  change (max (max n t.peak) z.peak).size ≤ _ at pk
  have dense := placedDenseP w l a rp wp cnt top (by omega) (by omega) completion (int_entry_word U (uw.trans denom.le))
  have applyU := Kern.applyFramePublic w l.product 2 20 21 (by decide) (by decide) (by decide) B U W dp
    (entry_of_width B bw) (entry_of_width _ uw) denom.le denom.dot (entry_of_width _ (hw.trans denom.le)) lim (by omega) (by omega)
  have buffer (addr n : ℕ) (lo : l.base≤addr) (hi : addr+n≤l.work) : Buffer l.fp l.work addr n :=
    ⟨⟨by pib,Or.inr lo⟩,hi⟩
  have project := Kern.blockFrameGram w A l.fp p (changedBasis cp d) (projectedBasis cp m d) 21 41 18 22 1 (d-1) _
    l.high (by pib) (buffer _ _ (by pib) (by pib)) (buffer _ _ (by pib) (by pib))
    (by decide) (by decide) (by decide) (by decide)
    gr (gram_operands A (fullColRank_mul_intMatrix B ad.independent U (C5.completion_unit_all _))) blk (by omega) (by omega) (by omega) (by omega)
  have meter := placedMeterP w l a top (by omega) (by omega) (mw.trans denom.le)
    ((Nat.size_le_size (show arithmeticFee n≤arithmeticFee n+t.localOps+z.localOps by omega)).trans bill)
  obtain ⟨_,lll⟩ := InstallWindow.lllFrameP w T l.fp p (projectedBasis cp m d) (tailChange cp m d) (arithmeticFee n) n
    l.high (by pib) (by pib) (by pib) (by pib) limT (by omega) (by omega) inner
    (plane_of_width _ (tw.trans denom.le)) (change_plane_of_width _ (vw.trans denom.le))
    ((Nat.size_le_size (Nat.le_add_right _ _)).trans bill) ((Nat.size_le_size (le_max_left _ _)).trans pk)
  obtain ⟨_,emb⟩ := InstallWindow.embedCombineFrameP w U t.out l.fp p (fullChange cp d) (tailChange cp m d) (embedded cp m d) W
    l.high (by pib) (by pib) (by pib) (by pib) (by pib) (by pib) limD dp (by omega) (by omega)
    uw (by dsimp only [E,t,T,W,visitInnerOperands,d]; omega) denom.le denom.dot (vw.trans denom.le) (zw.trans denom.le)
  obtain ⟨_,finish⟩ := tidyMoveFrameP w B Z l.fp p l.bp (embedded cp m d) l.dst 24 (arithmeticFee n+t.localOps) (max n t.peak)
    l.high (by pib) l.basisHigh (by pib) l.outHigh
    (Or.inl l.basisEnd) (Or.inr (by pib)) (Or.inl l.outEnd) (by decide)
    (by pib) (by pib) (by pib) lim (by omega) (by omega) tidy (plane_of_width _ (bw.trans denom.le))
    (change_plane_of_width _ (zw.trans denom.le)) (change_plane_of_width _ (result.trans denom.le)) bill pk
  have numbers := SlideMemory.numericalRoom l.work m d
  eapply fun {f} (run : Top.PRule w SlideProgram.install (SlidePlacedInstall.area l) (inputs l a rp wp cnt) [] f) => (InstallWindow.ofPFrag run).safety
  apply Top.beginP
  apply Top.advanceListP (ts := SlideInstall.denseTexts) dense
  · exact fun _ h => h
  · intro i h; dsimp only [m,d,p,cp] at *; placed_kernel_bounds l
  adv applyU
  adv project
  adv meter
  adv lll
  adv emb
  adv finish
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
