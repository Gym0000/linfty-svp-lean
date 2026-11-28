import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Path
import LinftySVP.Layered.Impl.ReduceBasis.TopRemaining

/-! An explicit candidate public budget and the remaining instruction-safety
obligation. Output, complete change words, exterior and component cost follow
from the independently proved canonical run, by same-run uniqueness. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known reg field change)
open ArrayAudit (facts)

/-- The one-page public budget; its bounds do not hide a choice of budget. -/
def installBudget4 {m d} (a : Input) (cp : ℕ) (M : Mat m d) (z : Coeff d) : Budget :=
  ⟨SlideInstall.componentFee4 (installArgs M z) cp,cp+page a.n a.S,
    stdWidth a+addressBits (cp+page a.n a.S)+2⟩

theorem installBudget4_relative {m d} (a : Input) (cp : ℕ) (M : Mat m d) (z : Coeff d) :
    RelativeBudget a cp (installBudget4 a cp M z) := ⟨le_rfl,le_rfl⟩

/-- Only the run in the proposed window is assumed here. All semantics,
framing and fees are proved from the canonical run. This is still a premise,
not an implementation of the child in the public budget. -/
def InstallWindowRun4 {m d} (a : Input) (cp : ℕ) (M : Mat m d) (z : Coeff d) : Prop :=
  ∀ w, (installBudget4 a cp M z).fits w → ∀ u,
    Represents (facts (SlidePort.seed cp (installArgs M z) .install)) u →
    ∃ v k, Steps w SlideProgram.install u v k

theorem installChildPath4_of_windowRun {m d} (a : Input) (cp : ℕ) (M : Mat m d) (z : Coeff d)
    (hp : 257<cp) (ad : SlideOracleV2.Admissible M) (hm : m≤a.n)
    (run : InstallWindowRun4 a cp M z) :
    InstallChildPath cp M z (cp+page a.n a.S) (installBudget4 a cp M z) := by
  intro w fit u pre
  obtain ⟨v,k,path⟩ := run w fit u pre
  obtain ⟨bd,go⟩ := SlideInstall.canonicalFullPaid4 (installArgs M z) cp hp ad
  obtain ⟨v',j,other,fee,frame,out⟩ := go bd.window bd.fits_window u pre
  have same := uniqueMemory path other
  subst v
  have count := SlideFuel.count_unique path other
  have paid : k ≤ SlideInstall.componentFee4 (installArgs M z) cp := count.le.trans fee
  have inside := SlideInstall.top_in_page (installArgs M z) cp a.S hm (ad.columns_le_rows.trans hm)
  refine ⟨v',k,path,paid,paid.trans (SlideInstall.componentFee4_le_work (installArgs M z) ad cp),?_,
    SlideInstall.observe (installArgs M z) cp out,SlideInstall.resultWords_change4 (installArgs M z) cp out⟩
  exact frame.mono (Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl inside))

/-- The public child rule retains the component bound instead of install.work. -/
theorem installChildP4 {m d} (w : Window) (cp : ℕ) (M : Mat m d) (z : Coeff d) (top : ℕ) (b : Budget)
    (hp : 257<cp) (ad : SlideOracleV2.Admissible M) (h : InstallChildPath cp M z top b) (fit : b.fits w) :
    PRule w SlideProgram.install (Finset.Ico 3 257 ∪ Finset.Ico cp top) (childSeedSlices cp M z)
      [change (SlidePort.outputBase cp m d) (C5.install M z).out]
      (SlideInstall.componentFee4 (installArgs M z) cp) := by
  intro u pre
  have seed := childSeed_of_slices cp M z u pre
  obtain ⟨v,k,path,_,_,frame,_,out⟩ := h w fit u seed
  have counted := SlideInstall.everyRun_componentFee4 (installArgs M z) cp hp ad seed path
  exact ⟨v,k,path,counted.1,frame,out,trivial⟩

/-- Exact numerical remainder after the dense prefix, width meters and LLL
work have been separated. The equality keeps all four extra numeric costs. -/
def installNumericFee4 {m d} (M : Mat m d) (z : Coeff d) : ℕ :=
  SlideMemory.applyFee m d (C5.width M+C5.width (intMatrixRat (SlideInstall.installed (installArgs M z))))+
  SlideShort.blockFee (SlideInstall.shifted (installArgs M z)) (d-1)+SlideLLL.wrapperFee m (d-1)+
  SlidePlacedInstall.embeddedPrice (installArgs M z)+SlideMemory.tidyFrameFee M (SlideInstall.finalChange (installArgs M z))

theorem componentFee4_split {m d} (M : Mat m d) (z : Coeff d) (cp : ℕ) :
    SlideInstall.componentFee4 (installArgs M z) cp =
      SlideInstall.denseFee z+SlideInstall.meterFee (installArgs M z) cp+
      (C5.lll (SlideInstall.tailBasis (installArgs M z))).work+installNumericFee4 M z := by
  unfold SlideInstall.componentFee4 installNumericFee4
  simp only [installArgs]
  omega

/-- The precise residual sufficient for mm8's final allowance theorem. -/
theorem caller_component_le_allowance4 {m d} (M : Mat m d) (z : Coeff d) (cp : ℕ)
    (hd : 1 ≤ d) (hm : d ≤ m)
    (numeric : installNumericFee4 M z ≤ (C5.tidy M (SlideInstall.finalChange (installArgs M z))).work) :
    callerFrameFee m d+SlideInstall.componentFee4 (installArgs M z) cp ≤ installAllowance M z cp := by
  apply installFee_le_allowance M z cp _ hd hm
  rw [componentFee4_split]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
