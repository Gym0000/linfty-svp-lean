import LinftySVP.Layered.Impl.ReduceBasis.SlidePrimalFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPageV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private SlideInstall.coeff_park from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallProjection
open private SlideInstall.aboveBuffer from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallFinish
open private SlideInstall.meterRoom from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal
open ArrayAudit (facts)

private theorem projectPaid {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) (rank : FullColRank (shifted a)) :
    PaidRule (seqs projectionTexts) (projectionArea a fp hp) (active a fp) (projected a fp)
      (applyFee m d (width a.basis+width (intMatrixRat (installed a)))+(SlideShort.blockFee (shifted a) (d-1)+0)) := by
  let cp := SlidePort.scratchBase fp a .install
  let l := multiplicationRoom a fp hp
  let A := C5.applyChange a.basis (C5.completion a.coeff)
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom a fp
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  have sr : Buffer fp (bufferStart cp m d) (changedBasis cp d) (2*(m*d)) :=
    ⟨⟨by omega,Or.inr (by change fp+96 ≤ _; omega)⟩,by omega⟩
  have tr : Buffer fp (bufferStart cp m d) (projectedBasis cp m d) (2*(m*(d-1))) :=
    ⟨⟨by omega,Or.inr (by change fp+96 ≤ _; omega)⟩,by omega⟩
  apply startPaid
  apply advancePaid (paidApplyFrame l 0 1 2 20 21 (by decide) (by decide) (by decide) (by decide)
    (by decide) a.basis (C5.completion a.coeff))
  · slide_read_sources
  · exact Finset.subset_union_left
  apply advancePaid (SlideShort.blockPaid A fp (bufferStart cp m d) (changedBasis cp d) (projectedBasis cp m d)
    21 41 18 22 1 (d-1) hp (by omega) sr tr (by decide) (by decide) (by decide) (by decide) rank)
  · slide_read_sources
    all_goals apply (SlideMemory.park_scalar ..).mpr
    all_goals change _∉SlideMemory.applyArea (multiplicationRoom a fp hp)
    all_goals simp only [SlideMemory.applyArea,multiplicationRoom,SlideDescriptors.bank,Finset.mem_union,
      Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
    all_goals dsimp only [cp] at *; omega
  · exact Finset.subset_union_right
  apply finishPaid
  slide_read_sources
  all_goals first
    | apply (SlideMemory.park_scalar ..).mpr
    | (apply SlideMemory.park_plane; intro _ _ _)
    | (apply SlideInstall.coeff_park; intro _ _ _)
  all_goals simp only [SlideMemory.blockArea,SlideMemory.applyArea,multiplicationRoom,l,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at *
  all_goals dsimp only [cp] at *; omega

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· install_reads); (· intro i hi; install_bounds)))
private theorem finishPaidRun {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) (ad : SlideOracleV2.Admissible a.basis) (unit : IsUnit (finalChange a).det) :
    let cp := SlidePort.scratchBase fp a .install
    let p := bufferStart cp m d
    Paid (seqs finishTexts) (region fp (ceiling p m d)) (afterMeter a fp).At (SlideMemory.Known (resultWords a fp))
      ((C5.lll (tailBasis a)).work+SlideLLL.wrapperFee m (d-1)+(SlidePlacedInstall.embeddedPrice a+(tidyFrameFee a.basis (finalChange a)+0))) := by
  intro cp p
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom a fp
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  change embedded cp m d+2*(d*d)=p at ew
  have cap := SlideMemory.numericalRoom p m d
  have top₁ : LLL.limit p m d ≤ ceiling p m d := le_max_left .. 
  have top₂ : LLL.limit p m (d-1) ≤ ceiling p m d := (le_max_left ..).trans (le_max_right ..)
  have top₃ : LLL.limit p d d ≤ ceiling p m d := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have fpEnd : fp+96 ≤ p := by omega
  let T := C5.lll (tailBasis a)
  let R := C5.tidy a.basis (finalChange a)
  have source := SlideInstall.aboveBuffer fp p (projectedBasis cp m d) (2*(m*(d-1))) hp (by omega) (by omega)
  have tailOut := SlideInstall.aboveBuffer fp p (tailChange cp m d) (2*((d-1)*(d-1))) hp (by omega) (by omega)
  have firstU := SlideInstall.aboveBuffer fp p (fullChange cp d) (2*(d*d)) hp (by omega) (by omega)
  have wholeU := SlideInstall.aboveBuffer fp p (embedded cp m d) (2*(d*d)) hp (by omega) (by omega)
  have firstB := SlideInstall.aboveBuffer fp p (SlidePort.basisBase fp) (2*(m*d)) hp fb (by omega)
  have answer := SlideInstall.aboveBuffer fp p (SlidePort.outputBase fp m d) (2*(d*d)) hp (by omega) (by omega)
  have lll := SlideLLL.frame (tailBasis a) fp p (projectedBasis cp m d) (tailChange cp m d)
    0 18 22 23 (arithmeticFee (measureArg a)) (measureArg a) hp fpEnd source tailOut
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  stp advancePaid (lll.widen (fun _ x => x) (fun _ x => x)
    (Nat.add_le_add_right (SlideLLL.settled _ _ (SlideLLL.installNumerical _ a ad)) _))
  stp advancePaid (paidEmbedFrame (installed a) T.out fp p (fullChange cp d) (tailChange cp m d) (embedded cp m d)
    1 20 41 18 23 24 1 hp fpEnd firstU tailOut wholeU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  stp advancePaid (tidyFramePaid a.basis (finalChange a) ad.independent unit fp p (SlidePort.basisBase fp) (embedded cp m d)
    (SlidePort.outputBase fp m d) 0 1 2 24 10 (arithmeticFee (measureArg a)+T.localOps) (max (measureArg a) T.peak)
    hp fpEnd firstB wholeU answer (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))
  exact SlideMemory.finishPaid (by install_reads)

private theorem meterPaidRun {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    Paid meterText (feeWrites fp) (SlideMemory.Known (projected a fp)) (afterMeter a fp).At (meterFee a fp) := by
  obtain ⟨hi,space⟩ := SlideInstall.meterRoom a fp hp
  have path := SlideMemory.paidFee (meters a fp) fp 0 0 hp hi space
  dsimp only at path
  rw [meters_sum,Nat.zero_add,Nat.zero_max] at path
  let entry := Journal.entry (projected a fp)
  have read := path.widen (P' := SlideMemory.Known (projected a fp)) (fun u h =>
    Journal.read (j := entry) (fun _ hx => SlideMemory.known_of_mem h hx) (by slide_read_sources)) (fun _ => id) le_rfl
  apply keepPaid read (fun _ h => h) (fun _ h => h)
  intro u v init fr result
  exact Journal.record (j := entry) (fun _ hx => SlideMemory.known_of_mem init hx) fr result

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
