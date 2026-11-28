import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Chain
import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Resources

/-! All caller placement and fee assembly for C5Remaining.install. The two
remaining child obligations are stated for the actual selected round input. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known reg field change)

theorem installRoomAt4 {a : Input} {w : Window} {A : RationalBasis a.n}
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    InstallRoom4 w (frameBase w a.n) (workBase (frameBase w a.n) a.n)
      (projectBase (frameBase w a.n)) (coeffBase (frameBase w a.n) a.n) a.n (a.n-j.val) := by
  obtain ⟨fpEq,cpEq,pRoom,fRoom⟩ := rootRoom sz
  have hi := w.above
  have dn : a.n-j.val ≤ a.n := Nat.sub_le ..
  have nd := Nat.mul_le_mul_left a.n dn
  have dd := Nat.mul_le_mul dn dn
  constructor
  · exact (by omega)
  · omega
  · exact le_rfl
  · unfold projectBase SlideCalls.frameWords; omega
  · unfold coeffBase recordBase projectBase SlideCalls.frameWords; omega
  · unfold coeffBase recordBase projectBase SlideCalls.frameWords; omega
  · have small : 96+2*(a.n*(a.n-j.val))+4*((a.n-j.val)*(a.n-j.val))+(a.n-j.val) <
        96+54*(a.n+2)^2 := by nlinarith
    omega
  · omega
  · omega
  · have : 2*a.n+1 < page a.n a.S := by nlinarith
    omega
  · have : (2*a.n+1)*(a.n-j.val) < page a.n a.S := by nlinarith
    omega

/-- Safety of the concrete install text within its one-page budget,
proved by `installWindowRuns4`. -/
def InstallWindowRuns4 : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), ReachableRequest a A → ∀ j : Fin a.n,
    ∀ cp, 257<cp → InstallWindowRun4 a cp (roundBlock A j) (selectCoeff (roundBlock A j)).out

/-- The additional numerical stages fit within the tidy charge.
This bound is proved by `installNumericBounds4_holds`. -/
def InstallNumericBounds4 : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), ReachableRequest a A → ∀ j : Fin a.n,
    let M := roundBlock A j
    let z := (selectCoeff M).out
    installNumericFee4 M z ≤ (C5.tidy M (SlideInstall.finalChange (installArgs M z))).work

/-- Combines install execution safety and the numerical bound
to derive `InstallRules`. -/
theorem installRules_of_runs4 (runs : InstallWindowRuns4) (numeric : InstallNumericBounds4) : InstallRules := by
  intro a w A reach sz j
  let M := roundBlock A j
  let z := (selectCoeff M).out
  let fp := frameBase w a.n
  let cp := workBase fp a.n
  let top := cp+page a.n a.S
  let fee := SlideInstall.componentFee4 (installArgs M z) cp
  have room := installRoomAt4 sz j
  have fpHigh := room.high
  have cpHigh : 257<cp := by dsimp only [cp,fp]; have := room.frameEnd; omega
  have ad : SlideOracleV2.Admissible M :=
    ⟨by omega,Nat.sub_le ..,C5.Widths.projected_rank reach j⟩
  have fit : (installBudget4 a cp M z).fits w := childFits sz (installBudget4_relative a cp M z)
  have child := installChildP4 w cp M z top _ cpHigh ad (installChildPath4_of_windowRun a cp M z cpHigh ad le_rfl (runs a A reach j cp cpHigh)) fit
  have wide : stdWidth a ≤ (w.env 0).width := stdBelow sz le_rfl
  have bwords : ∀ i, bits (SlideWire.word M i) ≤ (w.env 0).width :=
    fun i => (C5.Widths.projected_words_std reach j i).trans wide
  have zwords : ∀ i, bits (z i) ≤ (w.env 0).width :=
    fun i => (C5.Widths.selected_words_std reach j i).trans wide
  have topHi : top ≤ w.hi := childRoom sz
  have endTop : SlidePort.coeffBase cp a.n (a.n-j.val)+(a.n-j.val) ≤ top := by
    have pageRoom := SlideInstall.page_room a.n a.S
    have dn : a.n-j.val ≤ a.n := Nat.sub_le ..
    unfold SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords
    dsimp only [top]
    nlinarith
  refine ⟨callerFrameFee a.n (a.n-j.val)+fee,?_,?_⟩
  · apply (fullInstallP_of_child4 w M z fp cp (projectBase fp) (coeffBase fp a.n) top fee
      room topHi endTop bwords zwords child).weaken (fun _ h => h) (fun _ _ _ _ h => h) _ le_rfl
    exact Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl topHi)
  · exact caller_component_le_allowance4 M z cp ad.positive ad.columns_le_rows (numeric a A reach j)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
