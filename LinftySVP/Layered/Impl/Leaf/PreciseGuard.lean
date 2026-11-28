import LinftySVP.Layered.Impl.Guard

/-! The exact C11 path preserves the leaf's higher live registers. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.PreciseGuard

open Algorithm Structured Model Kit
open private prepare less enough finish words reply ReadState ReplyState
  difference_width read_request publish_reply from LinftySVP.Layered.Impl.Guard

def writes (w : Window) := (Finset.range 15 ∪ ({ctl,257} : Finset ℕ)) ∪ Finset.Ico w.ptr (w.ptr+4)

local macro "arm_simp" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [less,enough,evalBlock,writesIn,writes,Finset.mem_Ico,Finset.mem_range,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (try simp (disch := omega) only [ite_eq_right, Nat.cast_sub (by omega), Int.toNat_natCast, *]) <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

private theorem select_reply (w : Window) (m : Memory) (mode : Bool) (x y : ℕ)
    (data : ReadState w (if mode then 1 else 0) x y m) (room : w.ptr+4 ≤ w.hi)
    (wx : bits (x : ℤ) ≤ (w.env 0).width) (wy : bits (y : ℤ) ≤ (w.env 0).width)
    (W : 10 ≤ (w.env 0).width) :
    ∃ u k, Steps w (.ifPos 10 (block less) (block enough)) m u k ∧ k ≤ 9 ∧
      SameOutside (writes w) m u ∧ ReplyState w (reply mode x y) u := by
  have above := w.above
  have reg : ctl < w.hi := by change 256 < _; omega
  have ctlMem : ctl ∈ writes w := Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
  obtain ⟨base,brk,top,one,firstWord,tag,secondWord,left,fee,test⟩ := data
  have tw : bits (m 10) ≤ (w.env 0).width := test ▸ difference_width y x wy wx
  have p2 : bits ((w.ptr : ℤ)+2) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+2 = (w.ptr+2 : ℕ) by omega]
    exact (cast_bits_le (show w.ptr+2 ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have ptr2 : ((w.ptr : ℤ)+2).toNat = w.ptr+2 := by omega
  have c0 : bits 0 ≤ (w.env 0).width := by change 0 ≤ _; omega
  have c1 : bits 1 ≤ (w.env 0).width := by change 1 ≤ _; omega
  have c2 : bits 2 ≤ (w.env 0).width := by change 2 ≤ _; omega
  have c5 : bits 5 ≤ (w.env 0).width := by change 3 ≤ _; omega
  have cm1 : bits (-1) ≤ (w.env 0).width := by change 1 ≤ _; omega
  have cm4 : bits (-4) ≤ (w.env 0).width := by change 3 ≤ _; omega
  by_cases lt : x < y
  · have pos : 0 < m 10 := by omega
    have safe : safeBlock w less m := by cases mode <;> arm_simp
    have written : writesIn (writes w) less m := by arm_simp
    refine ⟨_,_,Steps.ifTrue (r := 10) pos reg tw (Steps.block _ safe),by decide,evalBlock_frame written,?_⟩
    cases mode <;> constructor <;> (try simp [reply,lt,Nat.not_le.mpr lt]) <;> arm_simp
  · have off : ¬0 < m 10 := by omega
    have d := difference_width x y wx wy
    have safe : safeBlock w enough m := by cases mode <;> arm_simp
    have written : writesIn (writes w) enough m := by arm_simp
    refine ⟨_,_,Steps.ifFalse (r := 10) off reg tw (Steps.block _ safe),by decide,(evalBlock_frame written).update ctlMem 1,?_⟩
    cases mode <;> constructor <;> (try simp [reply,lt,Nat.le_of_not_gt lt,show ctl = 256 from rfl,Finsupp.update_apply]) <;> arm_simp

theorem path (w : Window) (mode : Bool) (x y : ℕ) (m : Memory)
    (data : PacketData w (words mode x y) m) (wx : bits (x : ℤ) ≤ (w.env 0).width)
    (wy : bits (y : ℤ) ≤ (w.env 0).width) (W : 10 ≤ (w.env 0).width) :
    ∃ u k, Steps w Guard.code m u k ∧ k ≤ 24 ∧ SameOutside (writes w) m u ∧ PacketData w (reply mode x y) u := by
  have tag : bits (if mode then (1:ℤ) else 0) ≤ (w.env 0).width := by cases mode <;> exact (by decide : _ ≤ 10).trans W
  obtain ⟨qs,qw,read⟩ := read_request data tag wx wy
  obtain ⟨r,k,rs,rk,rw,ret⟩ := select_reply w _ mode x y read data.room wx wy W
  have len : 1 ≤ (reply mode x y).length ∧ (reply mode x y).length ≤ 2 := by
    cases mode <;> simp [reply] <;> split <;> simp
  have small : bits ((reply mode x y)[0]?.getD 0) ≤ (w.env 0).width := by
    cases mode <;> simp only [reply,Bool.false_eq_true,ite_false,ite_true] <;> split <;>
      first | exact (by decide : bits 0 ≤ 10).trans W | exact (by decide : bits (-4) ≤ 10).trans W
  have room : w.ptr+4 ≤ w.hi := data.room
  obtain ⟨ps,pw,output⟩ := publish_reply ret len.1 (by omega) small
  have readWrites : writesIn (writes w) prepare m := by
    simp [writes,prepare,writesIn,Named.Op.lower,bank,Op.writeAddress,show ctl = 256 from rfl]
  have doneWrites : writesIn (writes w) finish r := by
    have above := w.above
    obtain ⟨base,brk,_,first,_,_,_⟩ := ret
    simp [writes,finish,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,
      base,brk,first,show ((w.ptr : ℤ)+1).toNat = w.ptr+1 by omega,
      show 4 ≠ w.ptr by omega,show 1 ≠ w.ptr by omega,
      show 1 ≠ w.ptr+1 by omega,Finset.mem_Ico] <;> omega
  exact ⟨_,_,(Steps.block _ qs).seq (rs.seq (Steps.block _ ps)),by change 8+(k+4) ≤ 24; omega,
    (evalBlock_frame readWrites).trans (rw.trans (evalBlock_frame doneWrites)),output⟩

end LinftySVP.Layered.Main.Impl.Leaf.PreciseGuard
