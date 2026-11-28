import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFrameWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Fields
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RuleReplay PointerChart
open private SlideAsk.startRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepare

private def copyRow : Row := [(161,⟨.nonneg,.any,false⟩),(164,⟨.address,.any,false⟩),(166,⟨.address,.any,false⟩)]
private def copyTree : PointerChart.Tree := eval% (PointerChart.candidate SlideCopy.code copyRow)

replay_short_rule copy from SlideCopy.paid replacing [Paid => FixedPaid] := by
  intro n x src dst
  apply FixedPaid.fromPlaced (SlideCopy.paid x src dst)
  intro u z w j h st
  apply borrowedFixed (fp := 258) (T := copyTree.read) (by decide) (by decide +kernel) (by decide +kernel) _ st
  change Row.Holds 258 copyRow u
  intro i v hit _
  simp only [copyRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp [loc,Value.Valid,Floor.Valid,Tag.Valid,h.size,h.source,h.dest]
  all_goals first | exact h.sourceHigh | exact h.destHigh

replay_short_rule plane from SlideMemory.paidCopyPlane replacing [
  Paid => FixedPaid,PaidRule => Tours.FixedRule,Fragment => Sweeps.FixedFrag,SlideMemory.Rule => FixedRule,
  SlideCopy.paid => copy,SlideInstall.keepPaid => Invoke.keepPaid,SlideMemory.startPaid => start,
  SlideMemory.advancePaid => advance,SlideMemory.finishPaid => finish,SlideStraightCost.paid => Sweeps.price,
  SlideMemory.twoWords => twice,SlideMemory.loadField => load]

replay_short_rule enterAsk from SlideAsk.startRegs replacing [SlideMemory.Rule => FixedRule] := by
  intro fp rp dst p m d
  exact ⟨SlideAsk.startRegs fp rp dst p m d,fixedOfDirect (by rfl) _⟩

replay_short_rule prepareAsk from SlideAsk.paidPrepare replacing [
  PaidRule => Tours.FixedRule,SlideMemory.Rule => FixedRule,Fragment => Sweeps.FixedFrag,
  Paid => FixedPaid,SlideMemory.paidCopyPlane => plane,SlideMemory.startPaid => start,SlideMemory.advancePaid => advance,
  SlideMemory.finishPaid => finish,SlideStraightCost.paid => Sweeps.price,SlideMemory.moveField => move,
  SlideMemory.addField => add,SlideMemory.saveLow => save,SlideMemory.loadField => load,SlideAsk.startRegs => enterAsk]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Fields
