import LinftySVP.Layered.Impl.Terminal.NextGate

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

theorem continue_header {w : Window} {m : Memory} (success : m 25=0) (room : 256 < w.hi) :
    let t := evalBlock Machine.stopTest m
    Steps w (block Machine.stopTest) m t 2 ∧ SameOutside ({8,120}:Finset ℕ) m t ∧ t 120=0 := by
  have safe : safeBlock w Machine.stopTest m := by
    simp [Machine.stopTest,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,success,show bits 0=0 by rfl]; omega
  exact ⟨Steps.block _ safe,block_frame _ _ (by decide),by simp [Machine.stopTest,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,success]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
