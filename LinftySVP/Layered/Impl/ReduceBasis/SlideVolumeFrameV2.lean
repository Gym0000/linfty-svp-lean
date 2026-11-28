import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeArrayV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPlaneFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideInnerPrefix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

theorem volumePaid {m d} (B : Mat m d) (p k : ℕ) (hp : 257<p) (ad : SlideOracleV2.Admissible B) :
    let q := d-k
    let b := (prefixVolume (denominator B) B q).num.natAbs.size
    PaidRule SlideVolume.arrayCode (Gram.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,reg 230 k,basis p B] [reg 190 (b+1),reg 206 b] (SlideVolume.arraySteps B k) := by
  intro q b
  let h := SlideVolume.inputHeads p m d k
  apply (SlideBudget.paid_iff (volume B p k hp) _).mpr
  apply (SlideBudget.actual_le_iff (volume B p k hp) _).mpr
  intro u pre w v j steps
  obtain ⟨rows,rank,base,count,data,_⟩ := pre
  have src := start hp B u h (by
    intro i z hit
    by_cases ix : i=70
    · subst i; simp [h,SlideVolume.inputHeads] at hit; subst z; exact (scalar_holds ..).mp count
    · have hs : LLL.basicHeaders p m d i=some z := by simpa [h,SlideVolume.inputHeads,ix] using hit
      exact SlideArray.heads u ((scalar_holds ..).mp rows) ((scalar_holds ..).mp rank) ((scalar_holds ..).mp base) i z hs) data
  obtain ⟨path,price⟩ := SlideVolume.arrayPaid hp (fun _ => none) B k ad
  obtain ⟨_,n,other,count,_,_⟩ := path.run path.budget.window u path.budget.fits_window src
  exact (SlideFuel.count_unique steps other).le.trans (count.trans price)

def frameSteps {m d} (B : Mat m d) (k : ℕ) := SlideFrameCopy.copyFee (2*(m*d))+
  (9+(3+(SlideVolume.arraySteps B k+(3+(3+0)))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· gram_caller_reads); (· intro i hi; gram_caller_bounds)))
theorem volumeFramePaid {m d} (B : Mat m d) (k fp p bp : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (ad : SlideOracleV2.Admissible B) :
    let b := (prefixVolume (denominator B) B (d-k)).num.natAbs.size
    PaidRule (SlideMatrices.volume 0 1 2 5 18 19) (volumeArea fp p m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 5 k,field fp 11 p,basis bp B]
      [field fp 18 (b+1),field fp 19 b] (frameSteps B k) := by
  intro b
  have bh := src.high
  have be := src.ending
  have bf := src.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  obtain ⟨ns,nt⟩ := extent p m d
  apply startPaid
  stp advancePaid (paidCopyPlane B fp 0 1 2 11 bp p hf bh (by omega) (by omega) (by decide) (by decide) (Or.inr be))
  stp advancePaid (SlideStraightCost.paid (basicRegs fp 0 1 11 m d p hf) (ok := rfl))
  stp advancePaid (SlideStraightCost.paid (loadField fp 5 k 230 hf) (ok := rfl))
  stp advancePaid (volumePaid B p k (by omega) ad)
  stp advancePaid (SlideStraightCost.paid (store fp 18 (b+1) 190 (by decide)) (ok := rfl))
  stp advancePaid (SlideStraightCost.paid (store fp 19 b 206 (by decide)) (ok := rfl))
  exact finishPaid (by gram_caller_reads)

theorem volumeActual {m d k h} (B : Mat m d) (l : SlideShort.Layout m d k h) (ad : SlideOracleV2.Admissible B) :
    SlideBudget.actual (SlideInner.volumePath l B) ≤ frameSteps B k := by
  apply (SlideBudget.paid_iff (SlideInner.volumePath l B) _).mp
  exact volumeFramePaid B k l.work (l.work+96) l.bp (by short_layout l) (by omega)
    ⟨⟨by short_layout l,Or.inl (by short_layout l)⟩,by short_layout l⟩ ad

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
