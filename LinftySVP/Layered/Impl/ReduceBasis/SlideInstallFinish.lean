import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlideEmbedCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit C5 MV SlideSteps
open SlideMemory (Buffer Journal Known reg field change)

def finishTexts := [SlideMatrices.lll 0 18 22 23,SlideMatrices.embedCombine 1 20 41 18 23 24,
  SlideMatrices.tidy 0 1 2 24 10]
def ceiling (p m d : ℕ) := max (LLL.limit p m d) (max (LLL.limit p m (d-1))
  (max (LLL.limit p d d) (SlideBlock.limit p m d (d-1))))
def region (fp top : ℕ) := Finset.Ico 3 257 ∪ Finset.Ico fp top
def resultWords {m d} (a : SlidePort.Args m d) (fp : ℕ) :=
  let T := C5.lll (tailBasis a)
  let R := C5.tidy a.basis (finalChange a)
  [reg 3 fp,field fp 10 (SlidePort.outputBase fp m d),field fp 12 (arithmeticFee (measureArg a)+T.localOps+R.localOps),
    field fp 13 (max (max (measureArg a) T.peak) R.peak),field fp 14 (SlidePort.descBase fp m d),
    field fp 15 (SlidePort.dataBase fp a .install),field fp 16 0,change (SlidePort.outputBase fp m d) R.out]

private theorem aboveBuffer (fp p x n : ℕ) (hf : 257<fp) (lo : fp+96 ≤ x) (hi : x+n ≤ p) : Buffer fp p x n :=
  ⟨⟨by omega,Or.inr lo⟩,hi⟩

macro "install_bounds" : tactic => `(tactic|
  (simp only [region,SlideMemory.productArea,SlideMemory.lllArea,SlideMemory.feeWrites,SlideMemory.meterWrites,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "install_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; install_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; install_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; install_bounds)))
macro "install_step " t:term : tactic => `(tactic|
  (apply $t; (· install_reads); (· intro _ _; install_bounds)))

/-- The suffix has one uniform physical budget for every incoming memory
carrying the measured debit, the actual projected basis and the parked words. -/
theorem finish {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    let cp := SlidePort.scratchBase fp a .install
    let p := bufferStart cp m d
    SlideSteps.Fragment (seqs finishTexts) (region fp (ceiling p m d)) (afterMeter a fp).At (Known (resultWords a fp)) := by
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
  have source := aboveBuffer fp p (projectedBasis cp m d) (2*(m*(d-1))) hp (by omega) (by omega)
  have tailOut := aboveBuffer fp p (tailChange cp m d) (2*((d-1)*(d-1))) hp (by omega) (by omega)
  have firstU := aboveBuffer fp p (fullChange cp d) (2*(d*d)) hp (by omega) (by omega)
  have wholeU := aboveBuffer fp p (embedded cp m d) (2*(d*d)) hp (by omega) (by omega)
  have firstB := aboveBuffer fp p (SlidePort.basisBase fp) (2*(m*d)) hp fb (by omega)
  have answer := aboveBuffer fp p (SlidePort.outputBase fp m d) (2*(d*d)) hp (by omega) (by omega)
  install_step SlideMemory.advance (SlideMemory.lllFrame (tailBasis a) fp p (projectedBasis cp m d) (tailChange cp m d)
    0 18 22 23 (arithmeticFee (measureArg a)) (measureArg a) hp fpEnd source tailOut
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  install_step SlideMemory.advance (SlideMemory.embedFrame (installed a) T.out fp p (fullChange cp d) (tailChange cp m d) (embedded cp m d)
    1 20 41 18 23 24 1 hp fpEnd firstU tailOut wholeU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  install_step SlideMemory.advance (SlideMemory.tidyFrame a.basis (finalChange a) fp p (SlidePort.basisBase fp) (embedded cp m d)
    (SlidePort.outputBase fp m d) 0 1 2 24 10 (arithmeticFee (measureArg a)+T.localOps) (max (measureArg a) T.peak)
    hp fpEnd firstB wholeU answer (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))
  exact SlideMemory.finishRule (by install_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
