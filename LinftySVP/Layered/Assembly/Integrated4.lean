import LinftySVP.Layered.Assembly.Integrated3
import LinftySVP.Layered.Impl.Leaf.Complete

/-! Conditional assembly with the complete C7 leaf program installed. -/

noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit Compose

/-- The remaining instruction slot belongs to the C5 reduction kernel. -/
structure PendingCode₄ where
  reduceBasis : Text

def PendingCode₄.toPendingCode₃ (pc₄ : PendingCode₄) : PendingCode₃ where
  reduceBasis := pc₄.reduceBasis
  leafPropose := Leaf.LoopRun.propose

/-- Install the other three parts of the certified leaf loop. The proposal
comes from the round-three text parameter. -/
def image₄ (pc₄ : PendingCode₄) : Image :=
  let prior := image pc₄.toPendingCode₃.toPendingCode
  { prior with part := fun
      | .leafStart => Leaf.Returning.start
      | .leafNext => Leaf.Advance.next
      | .leafEnd => Leaf.Returning.final
      | i => prior.part i }

theorem leafInstalled₄ (pc₄ : PendingCode₄) : Leaf.Installed (image₄ pc₄) where
  start_eq := rfl
  propose_eq := rfl
  next_eq := rfl
  end_eq := rfl
  limit := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem leafCodeRefines (s : Image) (installed : Leaf.Installed s)
    (t : Terminates s .leaf) :
    s.ForSpecs fun r sm => GridGeometry r → NodeWordsBound r → s.CallAt r sm .leafLimit →
      Local s .leaf (canonicalRow t) r sm := by
  intro r sm spec _ _ _ _
  apply canonicalLocal s .leaf t (Leaf.certificate s installed)
  apply installLocal (Leaf.Returning.installed_text s installed) (Leaf.localCertificate s installed)
  intro a w q hc L limit
  cases q with
  | leaf d c => exact Leaf.Certificate.local_refines s installed (Leaf.pays s installed spec hc) L limit

section PendingFields
variable (pc₄ : PendingCode₄)
local notation "S" => image₄ pc₄

end PendingFields

-- Reassemble the caller rows against the updated text and placement limit.
namespace Round4

open private Candidate.certified from LinftySVP.Layered.Impl.Candidate
open private Prime.certified from LinftySVP.Layered.Impl.Prime
open private Impl.Gamma.requestCall from LinftySVP.Layered.Impl.Gamma.Complete
open private Guard.certified from LinftySVP.Layered.Impl.Guard
open private ExactSmall.WithLLL.realize from LinftySVP.Layered.Impl.ExactSmall.Install
open private Impl.Grid.contract_of_price from LinftySVP.Layered.Impl.Grid.Contract
open private Merge.row from LinftySVP.Layered.Impl.Merge.Round2

variable (pc₄ : PendingCode₄)
local notation "S" => image₄ pc₄

private theorem adapters : Adapters.Installed S := ⟨fun _ => rfl, fun _ => rfl⟩
private theorem preprocessInstalled : Preprocess.Installed S := ⟨rfl, rfl, rfl, rfl⟩
private theorem mergeInstalled : Merge.Installed S := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem buildInstalled : Build.Installed S := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem terminalInstalled : Terminal.Installed S := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem amplifyInstalled : Amplify.Installed S := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dispatchInstalled : Dispatch.Installed S := ⟨rfl, rfl, rfl, rfl⟩

private theorem cutoffValue : (S).cutoff.value = 2 := cutoff_value pc₄.toPendingCode₃.toPendingCode
private theorem redSpec : ReductionSpec (S).reduction := reductionSpec pc₄.toPendingCode₃.toPendingCode
private theorem solverSpec : SmallSpec (S).smallSolver := smallSpec pc₄.toPendingCode₃.toPendingCode
private theorem geometry : GridGeometry (S).reduction :=
  gridGeometry_of_span _ gammaSpan_holds (redSpec pc₄)
private theorem reducedWords : ReducedWordsBound (S).reduction :=
  C5.reducedWordsBound_holds gammaWordsBound_holds _ (redSpec pc₄)
private theorem nodeWords : NodeWordsBound (S).reduction :=
  nodeWordsBound_holds _ (redSpec pc₄) gammaSpan_holds (reducedWords pc₄)
private theorem listWords : ListWordsBound (S).reduction :=
  listWordsBound_holds _ (redSpec pc₄) (nodeWords pc₄)
private theorem reportWords : ReportWordsBound (S).reduction :=
  reportWordsBound_holds _ (redSpec pc₄) (listWords pc₄)

private theorem callAt (site : Site) (child : SelectedRow S site.child) : SelectedCall S site :=
  Basic.callAt_of_row S _ _ site child.row child.contract (Adapters.adaptersAt S (adapters pc₄) _ _ site)

private def guardSelected : SelectedRow S .guard :=
  ⟨Guard.certificate S rfl, fun a w q hc L _ => (Guard.certified S _ _ a w q hc).2 L⟩

private def candidateSelected : SelectedRow S .candidate :=
  ⟨Candidate.certificate S rfl, fun a w q hc L _ =>
    (Candidate.certified S Candidate.IntegerPreimage.kernel _ _ a w q hc).2 L⟩

private def primeSelected : SelectedRow S .prime :=
  ⟨Prime.certificate S rfl, fun a w q hc L _ => (Prime.certified S _ _ a w q hc).2 L⟩

private def gammaSelected : SelectedRow S .gamma := by
  refine ⟨Impl.Gamma.certificate S rfl, ?_⟩
  intro a w q hc L _
  cases q with
  | gamma p => exact (Impl.Gamma.requestCall (S).reduction a w p hc.1).contract gammaWordsBound_holds L

private def exactSmallSelected : SelectedRow S .exactSmall := by
  let pass := ExactSmall.Fixed.pass_le_two (cutoffValue pc₄).le
  refine ⟨ExactSmall.certificate S rfl pass, ?_⟩
  intro a w q hc L _
  cases q
  have hd := hc.2 rfl
  apply (ExactSmall.WithLLL.realize (ExactSmall.LLL.contract pass) (S).reduction (S).smallSolver a w hd).contract
  · intro _
    simp only [protocol, dite_eq_left hd, resultPort, Model.small]
    rfl
  · intro y m hy
    exact Adapters.readCandidate_of_packet a w m y (packet_unique w _ m hy)

private def gridSelected : SelectedRow S .grid := by
  refine ⟨Impl.Grid.certificate S rfl, ?_⟩
  apply installLocal (s := S) (i := .grid) rfl (Impl.Grid.localCertificate S)
  intro a w q hc L _
  exact Impl.Grid.contract_of_price (S).smallSolver (@redSpec pc₄) (Impl.Grid.matrixPrice (S).reduction)
    a w q hc.1.2.1 hc.1.2.2 L (Impl.Grid.evidence S (S).reduction (S).smallSolver a w q hc)

private def mergeSelected : SelectedRow S .merge := by
  refine ⟨Merge.certificate S (mergeInstalled pc₄) (adapters pc₄) rfl, ?_⟩
  apply installLocal (Merge.text_eq S (mergeInstalled pc₄))
    (Merge.localCertificate S (mergeInstalled pc₄) (adapters pc₄) rfl)
  intro a w q hc L _
  exact (Merge.row S (mergeInstalled pc₄) (adapters pc₄) rfl _ _ a w q hc).2 (redSpec pc₄) L

private theorem basicFragments : Basic.Fragments S Basic.charges := by
  let prior := Basic.fragments pc₄.toPendingCode₃.toPendingCode
  refine ⟨?_, prior.budget⟩
  intro a w fit
  let paths := prior.paths a w fit
  exact ⟨paths.start, paths.prepare, paths.receive, paths.next, paths.finish⟩

end Round4

end LinftySVP.Layered.Main.Assembly
