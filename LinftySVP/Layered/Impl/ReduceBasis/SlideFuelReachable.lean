import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelCost
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraight
import LinftySVP.Algorithm.TimeCap
import LinftySVP.Layered.Impl.ReduceBasis.SlideProgram

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open private actionPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelPaid

def Bit (u : Memory) := u 9=0 ∨ u 9=1
def marked {d} (v : View d) (U : Change d) (s : Ledger) (n : ℕ) (u : Memory) :=
  state v U s n u ∧ Bit u

private theorem bitReset {u : Memory} (h : Bit u) : Bit (u.update ctl 1) := by
  simpa [Bit,Finsupp.update_apply,show ctl=256 from rfl] using h

private theorem markedReset {d} (v : View d) (U : Change d) (s : Ledger) (n : ℕ) {u} (h : marked v U s n u) :
    marked v U s n (u.update ctl 1) := ⟨stateReset v U s n u h.1,bitReset h.2⟩

private theorem markedAction {d} (v : View d) (act : Action) (U : Change d) (s : Ledger) (n : ℕ) :
    Paid (Layered.block act.ops) v.area (marked v U s n)
      (fun u => raw v U s.calls s.peak (act.amount s.ops) (act.fuel n) u ∧ Bit u) act.ops.length := by
  obtain ⟨b,run⟩ := actionPaid v act U s n
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨x,j,st,bd,fr,out⟩ := run w fit u h.1
  have er := (MV.Physical.blockRun act.ops u (by cases act <;> simp [Action.ops,Named.Op.lower])).memory st
  have flag : x 9=u 9 := by rw [er]; cases act <;> simp [Action.ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  exact ⟨x,j,st,bd,fr,out,by simpa [Bit,flag] using h.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
