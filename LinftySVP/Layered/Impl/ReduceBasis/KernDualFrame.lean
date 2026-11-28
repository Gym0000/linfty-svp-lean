import LinftySVP.Layered.Impl.ReduceBasis.KernDual
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem resultWidth {m d W X} {B : Mat m d} (D : DualWidths B W X) (rev num : Bool) (i : Fin m) (j : Fin d) :
    Rational.Width (SlideDual.resultMatrix B rev num i j) X := by
  have h := D.save (SlideDual.source num i) (SlideDual.source rev j)
  cases num with
  | false => exact h
  | true =>
    change Rational.Width (((dual B _ _).num : ℤ) : ℚ) X
    exact ⟨by simpa using h.num,by simpa [Kern.bits_one] using D.arithmetic.one.trans D.arithmetic.le⟩

/-- The existing paid plane-copy price on the explicit entry widths. -/
theorem copyP (w : Window) {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src)
    (slots : fp+50<w.hi) (hms : ms<50) (hds : ds<50) (hss : ss<50) (hts : ts<50) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) (mb : m<w.hi) (db : d<w.hi)
    (se : src+2*(m*d) ≤ w.hi) (de : dst+2*(m*d) ≤ w.hi) (sh : src<w.hi) (dh : dst<w.hi)
    (wide : ∀ i j, Rational.Width (A i j) (w.env 0).width) :
    Top.PRule w (SlideMatrices.copyMat ms ds ss ts) (copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (SlideFrameCopy.copyFee (2*(m*d))) :=
  reprice (paidCopyPlane A fp ms ds ss ts src dst hf hs hd apart si di sep)
    (Kern.copyPlaneP' w A fp ms ds ss ts src dst hf hs hd apart si di sep slots hms hds hss hts mb db
      se de sh dh (Kern.wordBits' A _ (fun i j => ⟨(wide i j).num,(wide i j).den⟩)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dual_frame_reads); (· intro i hi; dual_frame_bounds)))
theorem reverseP (w : Window) {m d W} (B : Mat m d) (fp p bp dst : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*(m*d))) (rank : FullColRank B)
    (lim : LLL.limit p m d < w.hi) (mh : m<w.hi) (dh : d<w.hi) (D : DualWidths B W (w.env 0).width) :
    Top.PRule w (SlideMatrices.dual true 0 1 2 18) (dualArea fp p dst m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 18 dst,field fp 11 p,basis bp B]
      [basis dst (reverseDual B)] (reverseFee B) := by
  obtain ⟨⟨bh,bf⟩,be⟩ := src
  obtain ⟨⟨oh,_⟩,oe⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  obtain ⟨room,base,upper⟩ := numericalRoom p m d
  have bound : SizePass.baseR p m d+2*(m*d)=SizePass.limit p m d := rfl
  have kernel := dualP w B true false p (by omega) rank lim.le mh.le D
  unfold DualRule at kernel
  rw [SlideDual.reverse_eq] at kernel
  have wide := resultWidth D true false
  rw [SlideDual.reverse_eq] at wide
  apply Top.beginP
  adv (copyP w B fp 0 1 2 11 bp p hf bh (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr be) mh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => Kern.width_mono (D.gram.basis i j) D.arithmetic.le))
  adv (Kern.basicRegsP w fp m d p hf (by omega) mh dh (by omega))
  adv kernel
  adv (Top.storeP w fp 42 (SizePass.baseR p m d) 173 (by decide) hf (by omega) (by omega))
  adv (copyP w (reverseDual B) fp 0 1 42 18 (SizePass.baseR p m d) dst hf (by omega) oh (by omega)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)) mh dh
    (by omega) (by omega) (by omega) (by omega) wide)
  exact Top.finishP (by slide_read_sources)

theorem returnP (w : Window) {d W} (U : Change d) (fp p up dst : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d))) (unit : IsUnit U.det)
    (lim : LLL.limit p d d < w.hi) (dh : d<w.hi) (D : DualWidths (intMatrixRat U) W (w.env 0).width) :
    Top.PRule w (SlideMatrices.returnDual 1 19 20) (dualArea fp p dst d d)
      [reg 3 fp,field fp 1 d,field fp 19 up,field fp 20 dst,field fp 11 p,change up U]
      [change dst (returnDual U)] (returnFee U) := by
  obtain ⟨⟨uh,_⟩,ue⟩ := src
  obtain ⟨⟨oh,_⟩,oe⟩ := out
  obtain ⟨room,base,upper⟩ := numericalRoom p d d
  have bound : SizePass.baseR p d d+2*(d*d)=SizePass.limit p d d := rfl
  have kernel := dualP w (intMatrixRat U) true true p (by omega)
    (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit U unit).ne_zero) lim.le dh.le D
  unfold DualRule at kernel
  rw [SlideDual.return_eq] at kernel
  have wide := resultWidth D true true
  rw [SlideDual.return_eq] at wide
  have first := transferSquareP w (SlideWire.changeGrid U) fp up p 1 19 11 hf uh (by omega) (Or.inl ue)
    (by omega) (by omega) (by omega) dh (by omega) (by omega) (by omega) (by omega)
    (fun i j => Kern.width_mono (D.gram.basis j i) D.arithmetic.le)
  change Top.PRule w _ _ _ [basis p (intMatrixRat U)] _ at first
  apply Top.beginP
  adv first
  adv (basicSlotsP w fp 1 1 11 d d p hf (by omega) (by omega) (by omega) dh dh (by omega))
  adv kernel
  adv (Top.storeP w fp 42 (SizePass.baseR p d d) 173 (by decide) hf (by omega) (by omega))
  adv (transferSquareP w (intMatrixRat (returnDual U)) fp (SizePass.baseR p d d) dst 1 42 20
    hf (by omega) oh (Or.inr (by omega)) (by omega) (by omega) (by omega) dh
    (by omega) (by omega) (by omega) (by omega) wide)
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
