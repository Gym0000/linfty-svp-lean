import LinftySVP.Layered.Impl.Terminal.Packet
import LinftySVP.Layered.Impl.Merge.Words
import LinftySVP.Layered.Impl.Leaf.Copy

/-! Publish the incumbent for both a normal completion and an interrupted
scan. The status word precedes its coordinates on every branch. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

namespace End
open Merge

def header : Ops :=
  [.const 13 1, .add 14 0 13, .add 17 14 13, .add 21 18 13, .add 22 17 18,
   .store 0 21, .store 1 22]

def storeTag : Named.Op (Fin 256) := .store 14 25
def writes (w : Window) : Finset ℕ := {13,14,17,21,22,257,w.ptr,w.ptr+1}

private def annotation (w : Window) (size : ℕ) : List Words.Instruction :=
  [.lit 13 1, .add 14 0 13 w.ptr 1, .add 17 14 13 (w.ptr+1) 1, .add 21 18 13 size 1,
   .add 22 17 18 (w.ptr+2) size, .store 0 21 w.ptr (size+1), .store 1 22 257 (w.ptr+2+size)]

structure Input (w : Window) (src : ℕ) (ws : List ℤ) (tag : ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  source : m 16 = src
  count : m 18 = ws.length
  status : m 25 = tag
  stored : Packet.Stored m src ws

local macro "header_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [annotation,Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,writes, *] <;>
    (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private theorem setHeader {w : Window} {m : Memory} {len : ℕ} (base : m 0 = w.ptr)
    (brk : m 1 = 257) (n : m 18 = len) (cap : w.ptr+2+len ≤ w.hi) :
    let u := evalBlock header m
    Steps w (block header) m u 7 ∧ SameOutside (writes w) m u ∧
    u w.ptr = ((len+1 : ℕ) : ℤ) ∧ u 257 = ((w.ptr+2+len : ℕ) : ℤ) ∧
    u 14 = ((w.ptr+1 : ℕ) : ℤ) ∧ u 17 = ((w.ptr+2 : ℕ) : ℤ) := by
  have high := w.above
  have ok : Words.valid w (writes w) (annotation w len) m := by header_words
  obtain ⟨safe,touched,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w header m at safe
  change writesIn (writes w) header m at touched
  change evalBlock header m = Words.replay (annotation w len) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_,?_,?_⟩ <;> rw [eqn] <;> header_words

private theorem setTag {w : Window} {m : Memory} {tag : ℤ} (ptr : m 14 = ((w.ptr+1 : ℕ) : ℤ))
    (value : m 25 = tag) (cap : w.ptr+1 < w.hi) (word : bits tag ≤ (w.env 0).width) :
    Steps w (.atom storeTag) m (m.update (w.ptr+1) tag) 1 := by
  have high := w.above
  have safe : safeOp w m (storeTag.lower bank 0) := by
    simp [storeTag,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      ptr,value,(by simpa using Leaf.address_word (w := w) cap.le),word]
    omega
  simpa [storeTag,Named.Op.lower,bank,Op.eval,ptr,value] using
    (Steps.atom (w := w) (m := m) storeTag (by intro d h; cases h) safe)

end End

def terminalEnd : Text := .seq (block End.header) (.seq (.atom End.storeTag) Leaf.Copy.code)

theorem end_path {w : Window} {m : Memory} {src : ℕ} {ws : List ℤ} {tag : ℤ}
    (h : End.Input w src ws tag m) (lo : w.ptr+2 ≤ src) (room : src+ws.length ≤ w.hi)
    (ww : ∀ z ∈ ws, bits z ≤ (w.env 0).width) (tw : bits tag ≤ (w.env 0).width) :
    ∃ u, Steps w terminalEnd m u (8*ws.length+12) ∧ SameOutside (footprint w) m u ∧
      PacketData w (tag::ws) u := by
  have high := w.above
  obtain ⟨f,frame,head,brk,addr,dst⟩ := End.setHeader h.base h.breakReg h.count (by omega)
  let v := evalBlock End.header m
  let t := v.update (w.ptr+1) tag
  have keep (i : ℕ) (hi : i ∉ End.writes w) : t i = m i := by
    have ne : i ≠ w.ptr+1 := by intro he; subst i; simp [End.writes] at hi
    exact (show t i = v i by simp [t,Finsupp.update_apply,ne]).trans (frame i hi)
  have status : v 25 = tag := (frame _ (by simp [End.writes]; omega)).trans h.status
  have step := End.setTag addr status (by omega) tw
  have cur : Leaf.Copy.Cursor t src (w.ptr+2) ws.length := by
    exact ⟨(keep 16 (by simp [End.writes]; omega)).trans h.source,
      (show t 17 = v 17 by simp [t,Finsupp.update_apply,show (17 : ℕ) ≠ w.ptr+1 by omega]).trans dst,
      (keep 18 (by simp [End.writes]; omega)).trans h.count⟩
  have stored : Leaf.Copy.Stored t src ws := fun i hi =>
    (keep _ (by simp [End.writes]; omega)).trans (h.stored i hi)
  obtain ⟨u,copy,copyFrame,out⟩ := Leaf.Copy.path (w := w) (by omega) (by omega) room (by omega)
    (Or.inl lo) cur stored ww
  have copyKeep {i : ℕ} (off : i ∉ Leaf.Copy.bankWrites) (before : i < w.ptr+2) :
      u i = t i := copyFrame _ (Leaf.Copy.reg_outside off before)
  have loKeep (i : ℕ) (hi : i ≤ 2) : u i = m i :=
    (copyKeep (by simp [Leaf.Copy.bankWrites]; omega) (by omega)).trans
      (keep _ (by simp [End.writes]; omega))
  have noBank (i : ℕ) (gt : 256 < i) : i ∉ Leaf.Copy.bankWrites := by simp [Leaf.Copy.bankWrites]; omega
  have fees : 7+(1+(8*ws.length+4)) = 8*ws.length+12 := by omega
  have sub : End.writes w ⊆ footprint w := by
    intro i hi
    simp [End.writes] at hi
    simp [footprint,Finset.mem_Ico]
    omega
  refine ⟨u,fees ▸ f.seq (step.seq copy),((frame.update (by simp [End.writes]) tag).mono sub).trans
    (copyFrame.mono (Leaf.Copy.writes_subset (by omega) (by omega))),
    ⟨(loKeep 0 (by decide)).trans h.base,(loKeep 1 (by decide)).trans h.breakReg,
     (loKeep 2 (by decide)).trans h.top,?_,?_,?_,?_⟩⟩
  · rw [copyKeep (noBank 257 (by decide)) (by omega)]
    simpa [t,v,Finsupp.update_apply,show (257 : ℕ) ≠ w.ptr+1 by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using brk
  · simpa only [List.length_cons] using (show w.ptr+(ws.length+1)+1 ≤ w.hi by omega)
  · rw [copyKeep (noBank w.ptr (by omega)) (by omega)]
    simpa [t,v,Finsupp.update_apply] using head
  · intro i hi
    cases i with
    | zero => simpa [t,Finsupp.update_apply] using copyKeep (noBank (w.ptr+1) (by omega)) (by omega)
    | succ i =>
      have ix : i < ws.length := by simpa using hi
      change u (w.ptr+1+(i+1)) = ws[i]
      simpa only [Nat.add_succ,Nat.succ_add,Nat.add_assoc] using out i ix

end LinftySVP.Layered.Main.Impl.Terminal
