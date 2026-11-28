import LinftySVP.Layered.Assembly.Integrated4
import LinftySVP.Layered.Impl.Build.Certified

/-! The installed C9 children on every specified reduction. -/
noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit
open private gridLocal from LinftySVP.Layered.Assembly.Integrated3
open private Round4.adapters Round4.mergeInstalled Round4.buildInstalled from
  LinftySVP.Layered.Assembly.Integrated4
open private Merge.row from LinftySVP.Layered.Impl.Merge.Round2

variable (pc : PendingCode₄)
local notation "S" => image₄ pc

theorem buildInstalled₄ : Build.Installed S := Round4.buildInstalled pc

/-- All three local contracts are available before a full table exists. -/
def buildChildrenOfSpec (x : Build.Ctx) (hr : ReductionSpec x.r)
    (sm : SmallSolution (S).cutoff.value) : Build.Raw.ChildRuns S x := by
  let reduced := C5.reducedWordsBound_holds gammaWordsBound_holds x.r hr
  let nw := nodeWordsBound_holds x.r hr gammaSpan_holds reduced
  let lw := listWordsBound_holds x.r hr nw
  apply Build.Raw.runsOfChildRows S x sm nw lw
  rintro site (rfl | rfl | rfl)
  · exact ⟨Impl.Grid.certificate S rfl, gridLocal S rfl x.r sm hr,
      Adapters.adaptersAt S (Round4.adapters pc) _ _ _⟩
  · let own := leafInstalled₄ pc
    refine ⟨Leaf.certificate S own, ?_, Adapters.adaptersAt S (Round4.adapters pc) _ _ _⟩
    apply installLocal (Leaf.Returning.installed_text S own) (Leaf.localCertificate S own)
    intro a w q hc L limit
    cases q with
    | leaf d c => exact Leaf.Certificate.local_refines S own (Leaf.pays S own hr hc) L limit
  · let own := Round4.mergeInstalled pc
    let ad := Round4.adapters pc
    refine ⟨Merge.certificate S own ad rfl, ?_, Adapters.adaptersAt S ad _ _ _⟩
    apply installLocal (Merge.text_eq S own) (Merge.localCertificate S own ad rfl)
    intro a w q hc L _
    exact (Merge.row S own ad rfl _ _ a w q hc).2 hr L

end LinftySVP.Layered.Main.Assembly
