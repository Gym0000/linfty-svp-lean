import LinftySVP.Layered.Impl.Prime.Prepare

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

private def chooseReturn : Ops := [.sub 15 5 14]
private def errorReturn : Ops := [.const 16 1]
private def successReturn : Ops := [.const 16 2,.add 17 0 4,.store 17 20]
private def commit : Ops := [.store 0 16,.add 17 0 3,.store 17 14,.add 17 17 16,.store 1 17]

def publish : Text := Prepare.sequence [
  block chooseReturn, .ifPos 15 (block errorReturn) (block successReturn), block commit]

/-- Numeric output interface of the search loop. On errors the candidate
register can contain any word, and is never read by the publishing code. -/
structure Reply (w : Window) (tag : ℤ) (p : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0
  signal : m 14 = tag
  prime : tag = 0 → m 20 = p

def replyWords (tag : ℤ) (p : ℕ) : List ℤ :=
  if tag = 0 then [0,p] else [tag]

private theorem word_addr {w : Window} {n : ℕ} (h : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private theorem int_offset (a b : ℕ) : ((a : ℤ)+b).toNat = a+b := by omega
private theorem word_offset (a b : ℕ) : bits ((a : ℤ)+b) = addressBits (a+b) := by rw [← Nat.cast_add]; rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

local macro "reply_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [chooseReturn,errorReturn,successReturn,
    commit,evalBlock,safeBlock,safeOp,writesIn,footprint,Named.Op.lower,bank,Op.instruction,
    Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,show ctl = 256 from rfl,
    Nat.add_assoc,Int.add_assoc,int_offset,word_offset, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right,ite_eq_left,
    int_offset,word_offset,Int.toNat_natCast,Nat.add_assoc,Nat.cast_add, Nat.cast_one, Int.add_assoc, *] <;>
  (repeat' apply And.intro) <;> first | rfl | assumption | exact True.intro | omega | skip)

private structure Chosen (w : Window) (tag : ℤ) (p : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  one : m 3 = 1
  signal : m 14 = tag
  len : m 16 = (replyWords tag p).length
  payload : tag = 0 → m (w.ptr+2) = p

private theorem choose {w tag p m} (h : Reply w tag p m) (room : w.ptr+3 ≤ w.hi)
    (sign : tag ≤ 0) (tw : bits tag ≤ (w.env 0).width)
    (pw : tag = 0 → bits (p : ℤ) ≤ (w.env 0).width) :
    let arm : Text := .ifPos 15 (block errorReturn) (block successReturn)
    ∃ v k, Steps w (block chooseReturn) m (evalBlock chooseReturn m) 1 ∧
      Steps w arm (evalBlock chooseReturn m) v k ∧ k ≤ 6 ∧
      SameOutside (footprint w) m v ∧ Chosen w tag p v := by
  have above := w.above
  have reg : ctl < w.hi := by change 256 < _; omega
  have w0 := word_addr (w := w) (n := 0) (by omega)
  have w1 := word_addr (w := w) (n := 1) (by omega)
  have w2 := word_addr (w := w) (n := 2) (by omega)
  have baseW := word_addr (w := w) (n := w.ptr) (by omega)
  have ptrW := word_addr (w := w) (n := w.ptr+2) (by omega)
  obtain ⟨base,brk,top,one,two,zero,signal,input⟩ := h
  let u := evalBlock chooseReturn m
  have read := Steps.block (w := w) (m := m) chooseReturn (by reply_eval)
  have keep : SameOutside (footprint w) m u := evalBlock_frame (ops := chooseReturn) (by reply_eval)
  have test : u 15 = -tag := by dsimp [u]; reply_eval
  have wtest : bits (u 15) ≤ (w.env 0).width := by
    rw [test]; change (-tag).natAbs.size ≤ _; rw [Int.natAbs_neg]; exact tw
  by_cases good : tag = 0
  · obtain rfl := good
    have word := pw rfl
    have write := Steps.block (w := w) (m := u) successReturn (by dsimp [u]; reply_eval)
    have kt : SameOutside (footprint w) u (evalBlock successReturn u) :=
      evalBlock_frame (ops := successReturn) (by dsimp [u]; reply_eval)
    have arm := Steps.ifFalse (r := (15 : Fin 256)) (a := block errorReturn)
      (m := u) (by change ¬0 < u 15; omega) reg wtest write
    refine ⟨_,6,read,arm,le_rfl,(keep.trans kt).update (by simp [footprint,show ctl = 256 from rfl]) 1,?_⟩
    constructor <;> dsimp [u,replyWords] <;> reply_eval
  · have write := Steps.block (w := w) (m := u) errorReturn (by reply_eval)
    have kt : SameOutside (footprint w) u (evalBlock errorReturn u) := evalBlock_frame (ops := errorReturn) (by reply_eval)
    have arm := Steps.ifTrue (r := (15 : Fin 256)) (b := block successReturn)
      (m := u) (by change 0 < u 15; omega) reg wtest write
    refine ⟨_,2,read,arm,by decide,keep.trans kt,?_⟩
    constructor <;> dsimp [u,replyWords] <;> reply_eval

private theorem committed {w tag p m} (h : Chosen w tag p m) (room : w.ptr+3 ≤ w.hi)
    (tw : bits tag ≤ (w.env 0).width) :
    let u := evalBlock commit m
    Steps w (block commit) m u 5 ∧ SameOutside (footprint w) m u ∧ PacketData w (replyWords tag p) u := by
  have above := w.above
  obtain ⟨base,brk,top,one,signal,len,payload⟩ := h
  have ptrW (i : ℕ) (h : i ≤ 3) := word_addr (w := w) (n := w.ptr+i) (by omega)
  have baseW := word_addr (w := w) (n := w.ptr) (by omega)
  have w1 := word_addr (w := w) (n := 1) (by omega)
  have w2 := word_addr (w := w) (n := 2) (by omega)
  have w0 := word_addr (w := w) (n := 0) (by omega)
  have brkW := word_addr (w := w) (n := 257) (by omega)
  have p1 := ptrW 1 (by decide); have p2 := ptrW 2 (by decide); have p3 := ptrW 3 (by decide)
  by_cases good : tag = 0 <;> simp [replyWords,good] at len ⊢ <;>
    refine ⟨Steps.block _ (by reply_eval),evalBlock_frame (ops := commit) (by reply_eval),?_⟩
  all_goals constructor <;> first | (solve | reply_eval) | skip
  all_goals
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i <;> reply_eval

theorem publish_path {w tag p m} (h : Reply w tag p m) (room : w.ptr+3 ≤ w.hi)
    (sign : tag ≤ 0) (tw : bits tag ≤ (w.env 0).width)
    (pw : tag = 0 → bits (p : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w publish m u k ∧ k ≤ 12 ∧ SameOutside (footprint w) m u ∧
      PacketData w (replyWords tag p) u := by
  obtain ⟨v,k,read,arm,bound,keep,data⟩ := choose h room sign tw pw
  obtain ⟨done,hold,out⟩ := committed data room tw
  let u := evalBlock commit v
  exact ⟨u,_,read.seq (arm.seq (done.seq (Steps.skip w u))),by omega,keep.trans hold,out⟩

end LinftySVP.Layered.Main.Impl.Prime
