import LinftySVP.Layered.Impl.Terminal.Program

/-! A refused C11 report bypasses the complete C2 call and exits the
actual outer loop with the incumbent already reached at this occurrence. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

private def stopWrites : Finset ℕ := {4,8,120,ctl}

private theorem stop_next {w : Window} {m : Memory} (tag : m 25 = -5) (room : 256 < w.hi) :
    ∃ u, Steps w terminalNext m u 4 ∧ SameOutside stopWrites m u ∧ u 4 = 0 := by
  have width : bits (-5 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 5 ≤ w.hi by omega)
  have widthPos : bits (5 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 5 ≤ w.hi by omega)
  let v := evalBlock Machine.stopTest m
  have safe : safeBlock w Machine.stopTest m := by
    simp [Machine.stopTest,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,tag,width,show bits 0 = 0 by rfl]
    omega
  have frame : writesIn stopWrites Machine.stopTest m := by
    simp [Machine.stopTest,stopWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have test : v 120 = 5 := by simp [v,Machine.stopTest,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tag]
  let op : Named.Op (Fin 256) := .const 4 0
  have off : Steps w (Machine.set 4 0) v (v.update 4 0) 1 := by
    apply Steps.atom op (by intro d e; cases e)
    change (∀ a ∈ [4], a < w.hi) ∧ ∀ z ∈ [0], bits z ≤ (w.env 0).width
    simp [show bits 0 = 0 by rfl]; omega
  have branch := Steps.ifTrue (r := (120 : Fin 256)) (b := Machine.liveNext)
    (by change 0 < v 120; omega) (show ctl < w.hi from room) (test ▸ widthPos) off
  exact ⟨_,(Steps.block _ safe).seq branch,(evalBlock_frame frame).update (by simp [stopWrites]) 0,by simp⟩

/-- The two texts in the skipped arm can include arbitrary callee code. The
return witness uses none of its instructions. -/
theorem refused_body_tail {w : Window} {m : Memory} (arm : Text)
    (live : m 3 = 0) (tag : m 25 = -5) (room : 256 < w.hi) :
    ∃ u, Steps w (.seq (Image.whenLive arm) terminalNext) m u 7 ∧
      SameOutside stopWrites m u ∧ u 4 = 0 := by
  have skip := Steps.ifFalse (r := (3 : Fin 256)) (a := arm) (b := .skip) (m := m)
    (by change ¬0 < m 3; omega) (show ctl < w.hi from room)
    (by change bits (m 3) ≤ _; rw [live]; exact Nat.zero_le _) (Steps.skip w m)
  have t : (m.update ctl 1) 25 = -5 := by simp [Finsupp.update_apply,show ctl = 256 by rfl,tag]
  obtain ⟨u,done,frame,out⟩ := stop_next t room
  exact ⟨u,skip.seq done,((SameOutside.refl stopWrites m).update (by simp [stopWrites]) 1).trans frame,out⟩

end LinftySVP.Layered.Main.Impl.Terminal
