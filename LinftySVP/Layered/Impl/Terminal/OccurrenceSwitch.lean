import LinftySVP.Layered.Impl.Terminal.OccurrenceWidths
import LinftySVP.Layered.Impl.Terminal.RecordLoop

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Merge

def sideRegs : Finset ℕ := {131,239,ctl}
def sideTest : Ops := [.sub 239 130 132,.mul 239 239 239]

theorem side_path (x : ScanPacket) (i : Fin x.total) {m : Memory} (bounds : Widths x) (fit : x.Fits) (wide : stdWidth x.a ≤ x.w.width)
    (id : m 130=i.val) (left : m 132=x.left.length) (prior : m 131=parked x i.val)
    (right : m 133=x.rightBase) (zero : m 240=0) :
    ∃ v k, Steps x.w sideSwitch m v k ∧ k ≤ 6 ∧ SameOutside sideRegs m v ∧ v 131=(pointer x i.val : ℤ) := by
  let old : ℤ := (i.val : ℤ)-x.left.length
  let tr : List Signed.Line := [.sub 239 130 132 i.val x.left.length,.mul 239 239 239 old old]
  have b₁ : i.val.size ≤ payloadBits x.a+1 := (Nat.size_le_size i.isLt.le).trans bounds.total
  have b₂ := bounds.left
  have diff : bits old ≤ payloadBits x.a+2 := Random.bits_sub_le _ _ b₁ (b₂.trans (Nat.le_succ _))
  have sq := Random.bits_mul_le old old
  have outer : x.w.width ≤ (x.w.env 0).width := by simp [Window.env]; omega
  have budget := (Label.row_room x.a (i := 0) (Nat.zero_le _)).trans (wide.trans outer)
  have sTop : x.s ≤ x.w.hi := (Nat.le_add_right ..).trans fit.arena
  have room : 256 < x.w.hi := by have := fit.low; omega
  change addressBits i.val ≤ _ at b₁; change addressBits x.left.length ≤ _ at b₂
  have valid : Signed.valid x.w {239} tr m := by
    dsimp only [old] at diff
    simp [tr,old,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,id,left] <;> omega
  obtain ⟨safe,f,eval⟩ := Signed.trace room valid
  change safeBlock x.w sideTest m at safe; change writesIn {239} sideTest m at f; change evalBlock sideTest m=_ at eval
  let t := evalBlock sideTest m
  have word : t 239=old*old := by dsimp only [t]; rw [eval]; simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,
    Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply]
  have cap : bits (t 239) ≤ (x.w.env 0).width := by rw [word]; omega
  have frame := evalBlock_frame f
  have choose := (boundary x i.val).1
  by_cases eq : i.val=x.left.length
  · have flag : ¬0 < t 239 := by rw [word]; simp [old,eq]
    have read : t 133=x.rightBase := (frame 133 (by decide)).trans right
    have nil_ : t 240=0 := (frame 240 (by decide)).trans zero
    have rr : x.rightBase ≤ x.w.hi := (Nat.le_add_right ..).trans fit.rowsR
    have ok : addressBits x.rightBase ≤ (x.w.env 0).width := Rank.address_word x.w rr
    let u := t.update 131 x.rightBase
    have move : Steps x.w (.atom (Machine.mov 131 133)) t u 1 := by
      simpa [u,Machine.mov,Named.Op.lower,bank,Op.eval,read,nil_] using Steps.atom (w := x.w) (m := t) (Machine.mov 131 133)
        (by intro r h; cases h) (by simp [safeOp,Machine.mov,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,nil_,ok,show bits 0=0 by rfl]; omega)
    have pick := Steps.ifFalse (r := (239 : Fin 256)) (a := .skip) flag room cap move
    refine ⟨_,_,(Steps.block _ safe).seq pick,by decide,((frame.mono (by decide : ({239}:Finset ℕ) ⊆ sideRegs)).update
      (a := 131) (by decide) _).update (by decide) 1,?_⟩
    simp only [eq,if_true] at choose
    simp [u,Finsupp.update_apply,show ctl=256 by rfl,← choose,eq]
  · have flag : 0 < t 239 := by rw [word,mul_self_pos]; dsimp [old]; omega
    have pick := Steps.ifTrue (r := (239 : Fin 256)) (b := .atom (Machine.mov 131 133)) flag room cap (Steps.skip x.w t)
    exact ⟨t,_,(Steps.block _ safe).seq pick,by decide,frame.mono (by decide),
      ((frame 131 (by decide)).trans prior).trans (congrArg Nat.cast (by simpa only [if_neg eq] using choose))⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
