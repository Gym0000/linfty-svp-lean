import LinftySVP.Layered.Impl.Build.Wire

/-! A root success or a stop at any depth returns the exact addressed child packet.
The copy also covers the case where the parent's output overwrites its own saved stack. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open Merge.Words

private def beginCopy : Ops := [.const 10 1,.load 11 0,.add 11 0 11,.add 11 11 10,
  .const 12 2,.add 11 11 12,.load 7 11,.add 16 7 10,.add 17 0 10,.load 18 7,
  .const 8 0,.add 24 18 8]

private def closePacket : Ops := [.store 0 24,.const 10 1,.add 11 0 10,.add 11 11 24,
  .store 1 11,.const 4 0]

def publishPacket : Text := .seq (block beginCopy) (.seq Leaf.Copy.code (block closePacket))

private def regs : Finset ℕ := Finset.Ico 3 257

local macro "return_trace" : tactic => `(tactic|
  simp (disch := omega) [Merge.Words.valid,replay,Instruction.legal,Instruction.put,Instruction.value,
    Instruction.dest,Finsupp.update_apply,regs, *] <;> (repeat' apply And.intro) <;> omega)

private theorem begin_path {w : Window} {m : Memory} (len c n : ℕ)
    (base : m 0 = w.ptr) (head : m w.ptr = len) (child : m (w.ptr+len+1+2) = c)
    (result : m c = n) (low : w.ptr+len+1+2 < c) (room : c+1+n ≤ w.hi) :
    let u := evalBlock beginCopy m
    Steps w (block beginCopy) m u 12 ∧ SameOutside regs m u ∧
      Leaf.Copy.Cursor u (c+1) (w.ptr+1) n ∧ u 24 = n := by
  have above := w.above
  let b := w.ptr+len+1
  let tr : List Instruction := [.lit 10 1,.load 11 0 w.ptr len,.add 11 0 11 w.ptr len,
    .add 11 11 10 (w.ptr+len) 1,.lit 12 2,.add 11 11 12 b 2,.load 7 11 (b+2) c,
    .add 16 7 10 c 1,.add 17 0 10 w.ptr 1,.load 18 7 c n,.lit 8 0,.add 24 18 8 n 0]
  have ok : Merge.Words.valid w regs tr m := by dsimp only [tr,b]; return_trace
  obtain ⟨safe,frame,e⟩ := Merge.Words.trace (by (change 256 < _; omega)) ok
  change evalBlock beginCopy m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [e]
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> simp [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem close_path {w : Window} {m : Memory} (n : ℕ) (base : m 0 = w.ptr)
    (br : m 1 = 257) (len : m 24 = n) (room : w.ptr+1+n ≤ w.hi) :
    let u := evalBlock closePacket m
    Steps w (block closePacket) m u 6 ∧ SameOutside ({4,10,11,257,w.ptr} : Finset ℕ) m u ∧
      u w.ptr = n ∧ u 257 = (w.ptr+n+1 : ℕ) ∧ u 4 = 0 := by
  have above := w.above
  let tr : List Instruction := [.store 0 24 w.ptr n,.lit 10 1,.add 11 0 10 w.ptr 1,
    .add 11 11 24 (w.ptr+1) n,.store 1 11 257 (w.ptr+1+n),.lit 4 0]
  have ok : Merge.Words.valid w {4,10,11,257,w.ptr} tr m := by dsimp only [tr]; return_trace
  obtain ⟨safe,frame,e⟩ := Merge.Words.trace (by (change 256 < _; omega)) ok
  change evalBlock closePacket m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [e]
  simp (disch := omega) [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply] <;> omega

private theorem publish {w : Window} {c len : ℕ} {words : List ℤ} {m : Memory}
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = w.hi) (head : m w.ptr = len)
    (child : m (w.ptr+len+1+2) = c) (size : m c = words.length)
    (data : Stored m (c+1) words) (low : w.ptr+len+1+2 < c) (room : c+words.length+1 ≤ w.hi)
    (width : ∀ z ∈ words, bits z ≤ (w.env 0).width) :
    ∃ z, Steps w publishPacket m z (8*words.length+22) ∧ SameOutside (footprint w) m z ∧
      PacketData w words z ∧ z 4 = 0 := by
  have above := w.above
  obtain ⟨first,ff,cursor,n⟩ := begin_path len c words.length base head child size low (by omega)
  let u := evalBlock beginCopy m
  have fromChild : Stored u (c+1) words := data.keep
    (fun i lo _ => ff i (by simp [regs,Finset.mem_Ico]; omega))
  obtain ⟨v,cp,fc,moved⟩ := Leaf.Copy.path (w := w)
    (by omega : 257 < c+1) (by omega : 257 < w.ptr+1) (by omega) (by omega) (Or.inl (by omega))
    cursor fromChild width
  have atReg (r : ℕ) (h : r ≤ 2 ∨ r = 24) : v r = u r :=
    fc r (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_Ico]; omega)
  have base' := (atReg 0 (by simp)).trans ((ff 0 (by decide)).trans base)
  have br' := (atReg 1 (by simp)).trans ((ff 1 (by decide)).trans br)
  obtain ⟨last,fs,header,breakVal,stop⟩ := close_path words.length base' br' ((atReg 24 (by simp)).trans n) (by omega)
  let z := evalBlock closePacket v
  have restored (r : ℕ) (h : r ≤ 2) : z r = m r :=
    (fs r (by simp; omega)).trans ((atReg r (Or.inl h)).trans (ff r (by simp [regs]; omega)))
  refine ⟨z,?_,(ff.mono ?_).trans ((fc.mono (Leaf.Copy.writes_subset (by omega) (by omega))).trans
    (fs.mono ?_)),⟨(restored 0 (by decide)).trans base,(restored 1 (by decide)).trans br,
    (restored 2 (by decide)).trans top,breakVal,by omega,header,?_⟩,stop⟩
  · rw [show 8*words.length+22 = 12+(8*words.length+4+6) by omega]
    exact first.seq (cp.seq last)
  · intro i hi
    simp [regs,footprint,Finset.mem_Ico] at hi ⊢; omega
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    simp [footprint,Finset.mem_Ico]; omega
  · intro i hi
    exact (fs _ (by simp; omega)).trans (moved i hi)

theorem publish_path {x : Ctx} {words : List ℤ} {m : Memory} (h : Back x words m)
    (hdr : m x.w.ptr = x.payload.length) (child : m (x.base+2) = x.child.ptr)
    (width : WordBound x.a words) :
    ∃ z, Steps x.w publishPacket m z (8*words.length+22) ∧ SameOutside (footprint x.w) m z ∧
      PacketData x.w words z ∧ z 4 = 0 := by
  have room := x.scalar_room (i := 0) (Nat.zero_le _)
  rw [x.slot_zero] at room
  have fit := h.room
  rw [x.child_top] at fit
  exact publish h.base h.brkReg h.top hdr child h.head h.word
    (show x.base+2 < x.child.ptr by omega) fit (fun z hz => (width z hz).trans
      ((payload_fits_word x.a).trans (x.fits.2.trans (by simp [Window.env]; omega))))

end LinftySVP.Layered.Main.Impl.Build
