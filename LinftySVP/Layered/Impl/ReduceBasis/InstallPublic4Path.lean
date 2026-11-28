import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic3
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallReturnsV2

/-! Canonical install with its full rational change plane and its component
step bound retained. No denominator is recovered from the decoder. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private SlideInstall.projectPaid SlideInstall.finishPaidRun SlideInstall.meterPaidRun
  from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallCanonicalFeesV2
open private SlideInstall.balance from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallReturnsV2
open private C5.completion_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open ArrayAudit (facts)

/-- The component bound, before replacing it by the whole install work. -/
def componentFee4 {m d} (a : SlidePort.Args m d) (fp : ℕ) : ℕ :=
  denseFee a.coeff+((applyFee m d (width a.basis+width (intMatrixRat (installed a)))+
    (SlideShort.blockFee (shifted a) (d-1)+0))+(meterFee a fp+
    ((C5.lll (tailBasis a)).work+SlideLLL.wrapperFee m (d-1)+
      (SlidePlacedInstall.embeddedPrice a+(tidyFrameFee a.basis (finalChange a)+0)))))

theorem componentFee4_le_work {m d} (a : SlidePort.Args m d)
    (ad : SlideOracleV2.Admissible a.basis) (fp : ℕ) :
    componentFee4 a fp ≤ (C5.install a.basis a.coeff).work := SlideInstall.balance a ad fp

/-- The same run returns all result words, including each denominator 1. -/
theorem canonicalFullPaid4 {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp)
    (ad : SlideOracleV2.Admissible a.basis) :
    Paid SlideProgram.install (region fp (top a fp))
      (Represents (facts (SlidePort.seed fp a .install)))
      (Known (resultWords a fp)) (componentFee4 a fp) := by
  let E := region fp (top a fp)
  have rank : FullColRank (shifted a) :=
    fullColRank_mul_intMatrix a.basis ad.independent _ (C5.completion_unit_all _)
  have pos := ad.positive
  have unit : IsUnit (finalChange a).det := C5.combine_unit (C5.completion_unit_all _)
    (C5.embed_unit 1 (by omega : 1+(d-1) ≤ d) _ (C5.lll_unit _))
  have limits := within a fp hp
  have first := keepPaid (denseActive a fp hp) (E := E)
    (Finset.subset_union_left.trans limits.1) (fun _ h => h) (fun _ _ _ _ h => h)
  have second := keepPaid (SlideInstall.projectPaid a fp hp rank) (E := E)
    (Finset.subset_union_right.trans limits.1) (fun _ h => h) (fun _ _ _ _ h => h)
  have meter := keepPaid (SlideInstall.meterPaidRun a fp hp) (E := E)
    limits.2 (fun _ h => h) (fun _ _ _ _ h => h)
  exact SlideLink.paid denseTexts _ first (SlideLink.paid projectionTexts _ second
    (meter.seq (SlideInstall.finishPaidRun a fp hp ad unit)))

theorem resultWords_change4 {m d} (a : SlidePort.Args m d) (fp : ℕ) {v : Memory}
    (h : Known (resultWords a fp) v) :
    (change (SlidePort.outputBase fp m d) (C5.install a.basis a.coeff).out).Holds v := by
  have result := known_of_mem h (by simp [resultWords] :
    change (SlidePort.outputBase fp m d) (C5.tidy a.basis (finalChange a)).out ∈ resultWords a fp)
  simpa only [install_model] using result

/-- This bound applies to any execution of the text from the same seed,
including a later independently established public-window execution. -/
theorem everyRun_componentFee4 {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp)
    (ad : SlideOracleV2.Admissible a.basis) {w : Window} {u v : Memory} {k : ℕ}
    (pre : Represents (facts (SlidePort.seed fp a .install)) u)
    (run : Steps w SlideProgram.install u v k) :
    k ≤ componentFee4 a fp ∧ Post a fp v ∧
      (change (SlidePort.outputBase fp m d) (C5.install a.basis a.coeff).out).Holds v := by
  obtain ⟨b,go⟩ := canonicalFullPaid4 a fp hp ad
  obtain ⟨v',j,path,fee,frame,out⟩ := go b.window b.fits_window u pre
  have same := uniqueMemory run path
  have count := SlideFuel.count_unique run path
  exact ⟨count.le.trans fee,same ▸ observe a fp out,same ▸ resultWords_change4 a fp out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
