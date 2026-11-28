import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortInvokeWires
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelCheckedLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Invoke
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideInvoke StageContract RuleReplay

extract_short_stage callerHead from SlideInvoke.transaction using head
extract_short_stage callerMiddle from SlideInvoke.transaction using middle
extract_short_stage callerTail from SlideInvoke.transaction using tail

replay_short_rule keepPaid from SlideInstall.keepPaid replacing [Paid => FixedPaid] := by
  intros
  apply FixedPaid.mk
  · apply SlideInstall.keepPaid <;> first | assumption | apply FixedPaid.spec; assumption
  · intro u hu
    apply FixedPaid.fixed <;> first | assumption | apply_assumption <;> assumption

replay_short_rule transaction from SlideInvoke.transaction replacing [Paid => FixedPaid] := by
  intro t args xs flag fp cp old pk x y D fee P Q hf sep eq legal unique holdP saved holdQ child
  have h := callerHead t args xs flag fp cp old pk x y D fee P Q hf sep eq legal unique holdP saved holdQ child.spec
  have m := callerMiddle t args xs flag fp cp old pk x y D fee P Q hf sep eq legal unique holdP saved holdQ child.spec
  have e := callerTail t args xs flag fp cp old pk x y D fee P Q hf sep eq legal unique holdP saved holdQ child.spec
  have first := FixedPaid.mk h (fixed := fun u hu => prepareFixed fp cp x xs hf sep legal unique u
    (((known_append _ _ _).mp hu.1).1))
  have last := FixedPaid.fromPlaced e (by
    intro u v w j before st
    have link := (scalar_holds ..).mp (((known_append _ _ _).mp before.2.2).1).1
    exact Call.restoreFixed flag hf (by omega) ((scalar_holds ..).mp before.1.1) link st)
  refine ⟨SlideInvoke.transaction t args xs flag fp cp old pk x y D fee P Q hf sep eq legal unique holdP saved holdQ child.spec,?_⟩
  rw [←SlideInvoke.codeAt t args xs flag eq]
  exact (first.before ((FixedPaid.mk m (fixed := fun u hu => child.fixed u hu.1)).seq last)).fixed

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Invoke
