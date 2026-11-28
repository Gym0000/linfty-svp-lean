import LinftySVP.Layered.Impl.Terminal.OneSidedEntry
import LinftySVP.Layered.Impl.Terminal.PaidLight
import LinftySVP.Layered.Impl.Terminal.FuelPath

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Directory

def bodyOnce (a : Input) (b : Candidate a.B) (T : ℕ) :=
  Bootstrap.queryBound a b+(lowered budgetText).size+(directoryFuel a T+23)+groupFuel T

private theorem assoc {a b c m u k} (h : FuelPath (.seq (.seq a b) c) m u k) : FuelPath (.seq a (.seq b c)) m u k := by
  obtain ⟨w,path⟩ := h
  refine ⟨w,Merge.Sequence.transport ?_ path⟩
  intro pc
  simp [lowered,Named.Stmt.lower,fragment_seq,Stmt.size,List.append_assoc,Nat.add_assoc]

end LinftySVP.Layered.Main.Impl.Terminal.Termination
