import LinftySVP.Layered.Assembly.BuildConditional

/-! Final assembly interface for the C5 reduction and C10 terminal proofs. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit Compose

/-- A single fuel bound for each available nonempty request at this selector pair,
covering all represented entries and chosen independently of the placed limit. -/
def NonemptyHaltsAt (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) : Prop :=
  ∀ (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B),
    Terminal.Component.HasEntries xs ys → s.available r (.terminal d z xs ys b) w →
      ∃ K, Halts ctl (lowered (Terminal.code s))
        (protocol r sm a w (.terminal d z xs ys b)).entry K

section Fields

/-- The two C5 fields and the two C10 fields for the installed image. -/
structure PendingKernels₆ (pc : PendingCode₄) where
  reduceBasisRow : SlotCert (image₄ pc) .reduceBasis
  reduceBasisCodeRefines : AtSelected (image₄ pc) .reduceBasis reduceBasisRow
  terminalTerminates : SelectedCall (image₄ pc) .reportBudget →
    SelectedCall (image₄ pc) .reportUpdate → (image₄ pc).ForSpecs (NonemptyHaltsAt (image₄ pc))
  terminalSim : (image₄ pc).ForSpecs fun r sm => GridGeometry r → ReportWordsBound r →
    (image₄ pc).CallAt r sm .reportBudget → (image₄ pc).CallAt r sm .reportUpdate →
      Terminal.Component.NonemptySim (image₄ pc) r sm

end Fields

open private Terminal.Component.chosen Terminal.Component.chosen_contract
  Terminal.Component.entries Terminal.Component.transport from LinftySVP.Layered.Impl.Terminal.Component

private def terminalRowAt (s : Image) (installed : Terminal.Installed s)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (stop : NonemptyHaltsAt s r sm)
    (a : Input) (w : Window) (q : Request a .terminal) (hc : s.available r q w) :
    Certificate (s.text .terminal) (protocol r sm a w q) := by
  classical
  cases q with
  | terminal d z xs ys b =>
    by_cases empty : xs = [] ∧ ys = []
    · obtain ⟨rfl, rfl⟩ := empty
      exact Terminal.Empty.certificate s installed.start installed.finish r sm a w d z b hc
    · exact (Terminal.text_eq s installed).symm ▸
        Terminal.Component.chosen (stop a w d z xs ys b (Terminal.Component.entries empty) hc)

private theorem terminalRowAt_contract (s : Image) (installed : Terminal.Installed s)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (stop : NonemptyHaltsAt s r sm)
    (run : Terminal.Component.NonemptySim s r sm) :
    ∀ a w q hc L, s.limit ≤ L → Contract (terminalRowAt s installed r sm stop a w q hc) w L := by
  classical
  intro a w q hc L limit
  cases q with
  | terminal d z xs ys b =>
    by_cases empty : xs = [] ∧ ys = []
    · obtain ⟨rfl, rfl⟩ := empty
      simpa only [terminalRowAt, and_self, dite_true] using Terminal.Empty.contract s installed.start installed.finish
        r sm a w d z b hc L
    · simp only [terminalRowAt, dite_eq_right empty]
      exact Terminal.Component.transport (Terminal.text_eq s installed).symm
        (Terminal.Component.chosen_contract _ (packet_unique w)
          (run a w d z xs ys b (Terminal.Component.entries empty) hc L limit))

open private Round4.adapters Round4.preprocessInstalled Round4.mergeInstalled Round4.terminalInstalled
  Round4.amplifyInstalled Round4.dispatchInstalled Round4.cutoffValue Round4.redSpec Round4.solverSpec
  Round4.geometry Round4.reducedWords Round4.nodeWords Round4.listWords Round4.reportWords Round4.callAt
  Round4.guardSelected Round4.candidateSelected Round4.primeSelected Round4.gammaSelected
  Round4.exactSmallSelected Round4.gridSelected Round4.mergeSelected Round4.basicFragments
  from LinftySVP.Layered.Assembly.Integrated4
open private buildCertificate buildLocal BuildConditional.buildCall BuildConditional.leafStop
  from LinftySVP.Layered.Assembly.BuildConditional
open private Preprocess.Call.chosenCertificate from LinftySVP.Layered.Impl.Preprocess
open private Parse.certified from LinftySVP.Layered.Impl.Parse
open private Candidate.certified from LinftySVP.Layered.Impl.Candidate
open private Prime.certified from LinftySVP.Layered.Impl.Prime
open private Impl.Gamma.requestCall from LinftySVP.Layered.Impl.Gamma.Complete
open private Guard.certified from LinftySVP.Layered.Impl.Guard
open private Write.certified from LinftySVP.Layered.Impl.Write
open private gridLocal from LinftySVP.Layered.Assembly.Integrated3
open private Merge.row from LinftySVP.Layered.Impl.Merge.Round2

namespace Final

variable (pc : PendingCode₄)
local notation "S" => image₄ pc

private theorem reportBudgetCall : SelectedCall S .reportBudget :=
  Round4.callAt pc .reportBudget (Round4.guardSelected pc)

private theorem reportUpdateCall : SelectedCall S .reportUpdate :=
  Round4.callAt pc .reportUpdate (Round4.candidateSelected pc)

variable (h : PendingKernels₆ pc)
include h

private theorem preprocessChild : Preprocess.SelectedChild S :=
  ⟨Round4.redSpec pc, Round4.callAt pc .reduction ⟨h.reduceBasisRow, h.reduceBasisCodeRefines⟩⟩

private theorem preprocessLocal (r : Reduction) (sm : SmallSolution (S).cutoff.value)
    (hr : ReductionSpec r) (call : (S).CallAt r sm .reduction) :
    Local S .preprocess (Preprocess.certificate S (Round4.preprocessInstalled pc) (preprocessChild pc h)) r sm := by
  let child := preprocessChild pc h
  apply installLocal (Preprocess.installed_text S (Round4.preprocessInstalled pc)) (Preprocess.localCertificate S child)
  intro a w q hc L limit
  cases q with
  | preprocess ell g =>
    let x : Preprocess.Call := ⟨a, w, ell, g⟩
    exact (Preprocess.Call.chosenCertificate x S child r sm hc).2 L limit hr call

private def preprocessSelected : SelectedRow S .preprocess :=
  ⟨_, preprocessLocal pc h _ _ (Round4.redSpec pc) (preprocessChild pc h).call⟩

private theorem terminalStop : (S).ForSpecs (NonemptyHaltsAt S) :=
  h.terminalTerminates (reportBudgetCall pc) (reportUpdateCall pc)

private def terminalRow (r : Reduction) (sm : SmallSolution (S).cutoff.value)
    (hr : ReductionSpec r) (hs : SmallSpec sm) :=
  terminalRowAt S (Round4.terminalInstalled pc) r sm (terminalStop pc h r sm hr hs)

private theorem terminalLocal (r : Reduction) (sm : SmallSolution (S).cutoff.value)
    (hr : ReductionSpec r) (hs : SmallSpec sm) (run : Terminal.Component.NonemptySim S r sm) :
    ∀ a w q hc L, (S).limit ≤ L → Contract (terminalRow pc h r sm hr hs a w q hc) w L :=
  terminalRowAt_contract S (Round4.terminalInstalled pc) r sm (terminalStop pc h r sm hr hs) run

private theorem terminalCall : SelectedCall S .terminal := by
  let hr : ReductionSpec (S).reduction := Round4.redSpec pc
  let hs : SmallSpec (S).smallSolver := Round4.solverSpec pc
  apply (S).assembleOfChild _ _ .terminal (Adapters.adaptersAt S (Round4.adapters pc) _ _ .terminal)
  intro a w q hc L limit
  have run := h.terminalSim _ _ hr hs (Round4.geometry pc) (Round4.reportWords pc)
    (reportBudgetCall pc) (reportUpdateCall pc)
  exact ⟨⟨terminalRow pc h _ _ hr hs a w q hc, terminalLocal pc h _ _ hr hs run a w q hc L limit⟩⟩

private theorem basicStop : Basic.Terminates S :=
  Basic.terminates S (Round4.basicFragments pc) _ _ gammaWordsBound_holds (Round4.reducedWords pc)
    (Round4.nodeWords pc) (Round4.listWords pc) (Round4.callAt pc .prime (Round4.primeSelected pc))
    (Round4.callAt pc .gamma (Round4.gammaSelected pc)) (Round4.callAt pc .preprocess (preprocessSelected pc h))
    (Round4.callAt pc .root (Round4.gridSelected pc)) (BuildConditional.buildCall pc .firstTree rfl)
    (BuildConditional.buildCall pc .secondTree rfl) (terminalCall pc h)

private def basicSelected : SelectedRow S .basic :=
  ⟨Basic.certificate S (basicStop pc h),
    Basic.codeRefines S (Round4.basicFragments pc) _ _ gammaWordsBound_holds (Round4.reducedWords pc)
      (Round4.nodeWords pc) (Round4.listWords pc) (Round4.callAt pc .prime (Round4.primeSelected pc))
      (Round4.callAt pc .gamma (Round4.gammaSelected pc)) (Round4.callAt pc .preprocess (preprocessSelected pc h))
      (Round4.callAt pc .root (Round4.gridSelected pc)) (BuildConditional.buildCall pc .firstTree rfl)
      (BuildConditional.buildCall pc .secondTree rfl) (terminalCall pc h) (basicStop pc h)⟩

private theorem amplifyStop : Amplify.Terminates S :=
  Amplify.terminates S (Round4.amplifyInstalled pc) (Round4.callAt pc .round (basicSelected pc h))
    (Round4.callAt pc .roundUpdate (Round4.candidateSelected pc)) (Amplify.update_fin S rfl (Round4.adapters pc))

private def amplifySelected : SelectedRow S .amplify :=
  ⟨Amplify.certificate S (amplifyStop pc h),
    Amplify.codeRefines S (Round4.amplifyInstalled pc) (Round4.callAt pc .round (basicSelected pc h))
      (Round4.callAt pc .roundUpdate (Round4.candidateSelected pc)) (Amplify.update_fin S rfl (Round4.adapters pc))
      (amplifyStop pc h)⟩

private theorem dispatchStop : Terminates S .dispatch :=
  Dispatch.terminates S (Round4.dispatchInstalled pc) (Round4.cutoffValue pc)
    (Round4.callAt pc .largeSolver (amplifySelected pc h)) (Round4.callAt pc .smallSolver (Round4.exactSmallSelected pc))

private def certs : (S).SpecCertificates :=
  fun r sm hr hs a w {i} =>
    match i with
    | .parse => Parse.certificate S rfl r sm a w
    | .parameters => Parameters.certificate S rfl r sm a w
    | .candidate => (Round4.candidateSelected pc).row r sm a w
    | .prime => (Round4.primeSelected pc).row r sm a w
    | .gamma => (Round4.gammaSelected pc).row r sm a w
    | .reduceBasis => h.reduceBasisRow r sm a w
    | .exactSmall => (Round4.exactSmallSelected pc).row r sm a w
    | .grid => (Round4.gridSelected pc).row r sm a w
    | .guard => (Round4.guardSelected pc).row r sm a w
    | .write => Write.certificate S rfl r sm a w
    | .preprocess => (preprocessSelected pc h).row r sm a w
    | .leaf => canonicalRow (BuildConditional.leafStop pc) r sm a w
    | .merge => (Round4.mergeSelected pc).row r sm a w
    | .terminal => terminalRow pc h r sm hr hs a w
    | .build => buildCertificate pc r sm hr a w
    | .basic => (basicSelected pc h).row r sm a w
    | .amplify => (amplifySelected pc h).row r sm a w
    | .dispatch => Dispatch.certificate S (dispatchStop pc h) r sm a w

end Final

variable (pc : PendingCode₄) (h : PendingKernels₆ pc)
local notation "S" => image₄ pc

/-- Install the specified certificate table and the corresponding physical contracts. -/
def obligations₆ : Obligations where
  image := S
  certificates := Final.certs pc h
  cubeMinkowski := Proofs.cubeMinkowski_holds
  euclideanTransference := Proofs.euclideanTransference_holds
  boxPeriodization := Proofs.boxPeriodization_holds
  weakPrimeDensity := Proofs.weakPrimeDensity_holds
  millerRabinError := Proofs.MillerRabin.millerRabinError_holds
  reductionGeometry := Round4.redSpec pc
  smallCorrect := Round4.solverSpec pc
  gammaSpan := gammaSpan_holds
  gammaWordsBound := gammaWordsBound_holds
  reducedWordsBound := C5.reducedWordsBound_holds
  nodeWordsBound := nodeWordsBound_holds
  listWordsBound := listWordsBound_holds
  reportWordsBound := reportWordsBound_holds
  reduceBasis := fun _ _ => h.reduceBasisCodeRefines
  exactSmall := fun _ _ => (Round4.exactSmallSelected pc).contract
  adapters := Adapters.adapters S (Round4.adapters pc)
  parse := fun r sm _ _ _ _ a w q hc L _ => (Parse.certified S r sm a w q hc).2 L
  parameters := fun r sm hr hs _ _ => Parameters.parametersCodeRefines S rfl r sm hr hs
  candidate := fun r sm _ _ _ _ a w q hc L _ =>
    (Candidate.certified S Candidate.IntegerPreimage.kernel r sm a w q hc).2 L
  prime := fun r sm _ _ _ _ a w q hc L _ => (Prime.certified S r sm a w q hc).2 L
  gamma := by
    intro r sm _ _ gw _ _ a w q hc L _
    cases q with
    | gamma p => exact (Impl.Gamma.requestCall r a w p hc.1).contract gw L
  preprocess := fun r sm hr _ _ _ _ call _ _ => Final.preprocessLocal pc h r sm hr call
  grid := fun r sm hr _ _ _ _ _ _ _ => gridLocal S rfl r sm hr
  leaf := fun r sm hr hs geo node call _ _ =>
    leafCodeRefines S (leafInstalled₄ pc) (BuildConditional.leafStop pc) r sm hr hs geo node call
  merge := by
    intro r sm hr _ _ _ _ _ _ _
    let own := Round4.mergeInstalled pc
    let ad := Round4.adapters pc
    apply installLocal (s := S) (i := .merge) (Merge.text_eq S own) (Merge.localCertificate S own ad rfl)
    exact fun a w q hc L _ => (Merge.row S own ad rfl r sm a w q hc).2 hr L
  build := fun r sm hr _ geo nw lw offset leaf merge _ _ =>
    buildLocal pc r sm hr geo nw lw offset leaf merge
  terminal := fun r sm hr hs geo rw budget update _ _ =>
    Final.terminalLocal pc h r sm hr hs (h.terminalSim r sm hr hs geo rw budget update)
  guard := fun r sm _ _ _ _ a w q hc L _ => (Guard.certified S r sm a w q hc).2 L
  basic := fun r sm _ _ _ _ gw rw nw lw _ prime gamma prep root first second term _ _ =>
    Basic.codeRefines S (Round4.basicFragments pc) r sm gw rw nw lw prime gamma prep root first second term
      (Final.basicStop pc h)
  amplify := fun _ _ _ _ round update _ _ =>
    Amplify.codeRefines S (Round4.amplifyInstalled pc) round update
      (Amplify.update_fin S rfl (Round4.adapters pc)) (Final.amplifyStop pc h)
  dispatch := fun r sm hr hs large small _ _ =>
    Dispatch.codeRefines S (Round4.dispatchInstalled pc) (Round4.cutoffValue pc) (Final.dispatchStop pc h) r sm hr hs large small
  write := fun r sm _ _ _ _ a w q hc L _ => (Write.certified S r sm a w q hc).2 L
  quotientUniform := quotientUniform_holds
  leafMoments := leafMoments_holds
  mergeMoments := mergeMoments_holds
  cappedTree := cappedTree_holds
  cover := cover_holds
  primeLoss := primeLoss_holds S
  superlatticeLoss := superlatticeLoss_holds S
  midpointLoss := midpointLoss_holds S
  extractionLoss := extractionLoss_holds S
  listLoss := listLoss_holds S
  workLoss := workLoss_holds S
  finiteRandomLoss := finiteRandomLoss_holds S
  primeCost := primeCost_holds
  gammaCost := gammaCost_holds
  reductionCost := C5.reductionCost_holds S
  gridCost := gridCost_holds
  treeCost := treeCost_holds
  terminalCost := terminalCost_holds
  smallCost := C14.smallCost S

/-- The compiled program depends only on the fixed text installed by pc. -/
theorem program_obligations₆ : program (obligations₆ pc h) = compileWith ctl (lowered (S).source) :=
  rfl

theorem main_assembled₆ : InfinitySVPSpec (program (obligations₆ pc h)) :=
  main_of_obligations (obligations₆ pc h)

end LinftySVP.Layered.Main.Assembly
