import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedStraight

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps ConditionBank

local macro "fixed_field " ops:ident fp:ident slot:ident r:ident : tactic => `(tactic| (
  apply FixedPiece.block ($ops $slot $r) _ _ (by simp [SlideWorkspace.getOps,SlideWorkspace.putOps,Named.Op.lower])
  intro u base
  have addr : (($fp : ℤ) + $slot).toNat = $fp + $slot := by omega
  simp [SlideWorkspace.getOps,SlideWorkspace.putOps,fixedOps,FixedAccess,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,base,
    addr,ConditionBank.high (n := $fp+$slot) (by omega)]))

theorem readFieldFixed (fp slot : ℕ) (r : R) (hi : 257 < fp) :
    FixedPiece (SlideWorkspace.get slot r) (fun u => u 3=(fp:ℤ)) (fun _ => True) := by
  fixed_field SlideWorkspace.getOps fp slot r

theorem writeFieldFixed (fp slot : ℕ) (r : R) (hi : 257 < fp) :
    FixedPiece (SlideWorkspace.put slot r) (fun u => u 3=(fp:ℤ)) (fun _ => True) := by
  fixed_field SlideWorkspace.putOps fp slot r

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
