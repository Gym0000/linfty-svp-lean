import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellFlowTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps RegisterBounds
open ArrayAudit (facts)
set_option maxRecDepth 65000

private def preparedEntry : ShellFlow.Info :=
  ⟨⟨2^160 ||| 2^161 ||| 2^162 ||| 2^164 ||| 2^168,2^164 ||| 2^168,2^164 ||| 2^168,0⟩,0⟩

private def preparedTree : ShellFlow.Tree := eval% ShellFlow.candidate (numericInstructions Pick.prepared) preparedEntry

private theorem preparedChecked :
    ShellFlow.checkFrom preparedTree.chart holesMask 0 (numericInstructions Pick.prepared)=true := by
  decide +kernel

/-- Every return of the actual prepared program preserves all seven parent controls.
The slot choice and the decreasing filter pointer are certified on reachable control-flow edges. -/
theorem shell_prepared_controls {m d} (C : Mat m d) (p : ℕ) (hp : 257<p) :
    KeepsControls Pick.prepared (Represents (facts (Rank.seed p C))) := by
  apply ShellFlow.protects preparedChecked
  intro u h
  refine ⟨trivial,false,preparedEntry,rfl,?_,?_⟩
  · exact basic_entry_holds C p hp u h
  · intro i _ hit; simp [preparedEntry] at hit

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
