import LinftySVP.Layered.Assembly.BuildRow

/-! The C9 row of the specified certificate table uses the installed DFS and
its three child runs. The remaining kernel fields belong to C5 and C10. -/
noncomputable section
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit Compose

variable (pc : PendingCode₄)
local notation "S" => image₄ pc

/-- The installed DFS supplies one bound for all physical entries of this request. -/
private def buildIterations (r : Reduction) (sm : SmallSolution (S).cutoff.value) (hr : ReductionSpec r)
    (a : Input) (w : Window) (q : Request a .build) (hc : (S).available r q w) :
    Build.Iterations S w (protocol r sm a w q) := by
  classical
  cases q with
  | build d k c =>
    let q : Request a .build := .build d k c
    by_cases fit : sized w a q.levels q.payload
    · let x : Build.Ctx := ⟨r,a,w,d,k,c,hc.1,fit⟩
      exact Build.Raw.iterations (buildInstalled₄ pc) x (buildChildrenOfSpec pc x hr sm) sm
    · exact Build.emptyIterations (fun _ entry => fit entry.choose_spec.choose_spec.1)

private def buildCertificate (r : Reduction) (sm : SmallSolution (S).cutoff.value) (hr : ReductionSpec r)
    (a : Input) (w : Window) (q : Request a .build) (hc : (S).available r q w) :
    Certificate ((S).text .build) (protocol r sm a w q) :=
  (buildIterations pc r sm hr a w q hc).certificate (buildInstalled₄ pc).finish

private theorem buildLocal (r : Reduction) (sm : SmallSolution (S).cutoff.value)
    (hr : ReductionSpec r) (geo : GridGeometry r) (nw : NodeWordsBound r) (lw : ListWordsBound r)
    (off : (S).CallAt r sm .offset) (leaf : (S).CallAt r sm .leaf) (merge : (S).CallAt r sm .merge) :
    ∀ a w q hc L, (S).limit ≤ L → Contract (buildCertificate pc r sm hr a w q hc) w L := by
  intro a w q hc L hL
  cases q with
  | build d k c =>
    let it := buildIterations pc r sm hr a w (.build d k c) hc
    apply Sim.toRefines (it.halts (buildInstalled₄ pc).finish) (fun u m he => ⟨u,he⟩)
      (fun y m h => packet_unique w y m h)
    intro _ t F hs live
    exact Build.sim_build Build.code Build.physicalCorrect S (buildInstalled₄ pc) r sm hr geo nw lw
      off leaf merge a w d k c hc L hL F t live hs

section Fields

end Fields

namespace BuildConditional

open private Round4.adapters Round4.preprocessInstalled Round4.mergeInstalled Round4.terminalInstalled
  Round4.amplifyInstalled Round4.dispatchInstalled Round4.cutoffValue Round4.redSpec Round4.solverSpec
  Round4.geometry Round4.reducedWords Round4.nodeWords Round4.listWords Round4.reportWords Round4.callAt
  Round4.guardSelected Round4.candidateSelected Round4.primeSelected Round4.gammaSelected
  Round4.exactSmallSelected Round4.gridSelected Round4.mergeSelected Round4.basicFragments
  from LinftySVP.Layered.Assembly.Integrated4


private theorem leafStop : Terminates S .leaf :=
  terminatesOfRow S .leaf (Leaf.certificate S (leafInstalled₄ pc))

private def leafSelected : SelectedRow S .leaf :=
  ⟨canonicalRow (leafStop pc), leafCodeRefines S (leafInstalled₄ pc) (leafStop pc) _ _
    (Round4.redSpec pc) (Round4.solverSpec pc) (Round4.geometry pc) (Round4.nodeWords pc) (Round4.callAt pc .leafLimit (Round4.guardSelected pc))⟩

private theorem buildCall (site : Site) (tree : site.child = .build) : SelectedCall S site := by
  apply (S).assembleOfChild _ _ site (Adapters.adaptersAt S (Round4.adapters pc) _ _ site)
  rw [tree]
  intro a w q hc L hl
  refine ⟨⟨buildCertificate pc _ _ (Round4.redSpec pc) a w q hc, ?_⟩⟩
  exact buildLocal pc _ _ (Round4.redSpec pc) (Round4.geometry pc) (Round4.nodeWords pc) (Round4.listWords pc)
    (Round4.callAt pc .offset (Round4.gridSelected pc)) (Round4.callAt pc .leaf (leafSelected pc))
    (Round4.callAt pc .merge (Round4.mergeSelected pc)) a w q hc L hl

end BuildConditional

end LinftySVP.Layered.Main.Assembly
