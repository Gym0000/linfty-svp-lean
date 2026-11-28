import LinftySVP.Layered.Impl.Leaf.Limit

/-! Leaf entry opens the loop and reads the two wire headers. Register 23
marks the first iteration, when the proposal parameters are initialized. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Structured Model Kit

private def startFlags : Ops :=
  [.const 3 0, .const 4 1, .const 5 1, .const 9 0, .const 23 1]
private def startRead : Ops :=
  [.load 24 0, .add 25 0 24, .add 25 25 4, .add 26 0 4, .load 27 26]

def leafStart : Text := .seq (block startFlags) (block startRead)

structure Started (w : Window) (a : Input) (q : Request a .leaf) (m : Memory) : Prop where
  packet : PacketData w q.payload m
  active : m 4 = 1
  branch : m 3 = 0
  status : m 5 = 1
  count : m 9 = 0
  first : m 23 = 1
  payloadSize : m 24 = (q.payload.length : ℤ)
  spill : m 25 = (w.ptr+q.payload.length+1 : ℕ)
  dimension : m 27 = a.n

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "start_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    startFlags,startRead,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_range,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem read_path {w : Window} {m : Memory} {p n : ℕ} (pos : 1 ≤ p)
    (room : w.ptr+p+1 ≤ w.hi)
    (base : m 0 = w.ptr) (one : m 4 = 1)
    (header : m w.ptr = p) (dim : m (w.ptr+1) = n)
    (width : bits (n : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock startRead m
    Steps w (block startRead) m u 5 ∧ SameOutside (Finset.Ico 24 28) m u ∧
      u 24 = p ∧ u 25 = (w.ptr+p+1 : ℕ) ∧ u 27 = n := by
  have above := w.above
  have addP : (w.ptr : ℤ)+p = (w.ptr+p : ℕ) := by omega
  have last : ((w.ptr+p : ℕ) : ℤ)+1 = (w.ptr+p+1 : ℕ) := by omega
  have a1 : (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) := by omega
  have u0 := address_word (w := w) (show w.ptr ≤ w.hi by omega)
  have u1 := address_word (w := w) (show w.ptr+1 ≤ w.hi by omega)
  have up := address_word (w := w) (show p ≤ w.hi by omega)
  have ua := address_word (w := w) (show w.ptr+p ≤ w.hi by omega)
  have uOne : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have n24 : w.ptr+1 ≠ 24 := by omega
  have n25 : w.ptr+1 ≠ 25 := by omega
  have n26 : w.ptr+1 ≠ 26 := by omega
  have writes : writesIn (Finset.Ico 24 28) startRead m := by
    simp [startRead,writesIn,Named.Op.lower,bankAddr,Op.writeAddress,Finset.mem_Ico]
  refine ⟨Steps.block _ (by start_eval),evalBlock_frame writes,?_,?_,?_⟩ <;> start_eval

private theorem flags_path {w : Window} {m : Memory} (room : 257 < w.hi) :
    let u := evalBlock startFlags m
    Steps w (block startFlags) m u 5 ∧ SameOutside {3,4,5,9,23} m u ∧
      u 3 = 0 ∧ u 4 = 1 ∧ u 5 = 1 ∧ u 9 = 0 ∧ u 23 = 1 := by
  have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have touched : writesIn ({3,4,5,9,23} : Finset ℕ) startFlags m := by
    simp [startFlags,writesIn,Named.Op.lower,bankAddr,Op.writeAddress]
  refine ⟨Steps.block _ (by start_eval),evalBlock_frame touched,?_,?_,?_,?_,?_⟩ <;> start_eval

theorem start_path {w : Window} {a : Input} {q : Request a .leaf} {m : Memory}
    (data : PacketData w q.payload m) (sizedInput : sized w a q.levels q.payload) (widths : q.widthOK) :
    ∃ u, Steps w leafStart m u 10 ∧ SameOutside (footprint w) m u ∧ Started w a q u := by
  have above := w.above
  have room := data.room
  have hlen : 0 < q.payload.length := by
    cases q
    simp [Request.payload, wordsB]
  have first : q.payload[0]'hlen = (a.n : ℤ) := by cases q; rfl
  have wn := widths (a.n : ℤ) (first ▸ List.getElem_mem hlen)
  have bound : stdWidth a ≤ (w.env 0).width :=
    sizedInput.2.trans (by simp [Window.env]; omega)
  have nWidth := wn.trans ((payload_fits_word a).trans bound)
  let t := evalBlock startFlags m
  obtain ⟨init,saved,set3,t4,set5,set9,set23⟩ := flags_path (w := w) (m := m) (by omega)
  have read i (hi : 23 < i) : t i = m i := saved i (by simp; omega)
  obtain ⟨later,keep,sz,sp,n⟩ := read_path (Nat.succ_le_of_lt hlen) room
    ((saved 0 (by decide)).trans data.base) t4 ((read _ (by omega)).trans data.head)
    ((read _ (by omega)).trans (by simpa [first] using data.word 0 hlen)) nWidth
  have keepBefore (i : ℕ) (hi : i < 24) : evalBlock startRead t i = t i :=
    keep i (by simp [Finset.mem_Ico,show ¬24 ≤ i by omega])
  have frame : SameOutside (footprint w) m (evalBlock startRead t) := by
    apply SameOutside.trans (saved.mono ?_) (keep.mono ?_)
    · intro i hi
      apply Finset.mem_union_left
      simp at hi
      simp [Finset.mem_range]; omega
    · intro i hi
      apply Finset.mem_union_left
      simp [Finset.mem_Ico] at hi
      simp [Finset.mem_range]; omega
  have top (i : ℕ) (hi : 27 < i) : evalBlock startRead t i = m i :=
    (keep i (by simp [Finset.mem_Ico]; omega)).trans (read i (by omega))
  refine ⟨_,init.seq later,frame,
    ⟨⟨?_,?_,?_,?_,room,?_,?_⟩,(keepBefore 4 (by decide)).trans t4,
      (keepBefore 3 (by decide)).trans set3,(keepBefore 5 (by decide)).trans set5,
      (keepBefore 9 (by decide)).trans set9,(keepBefore 23 (by decide)).trans set23,sz,sp,n⟩⟩
  · exact (keepBefore 0 (by decide)).trans ((saved 0 (by decide)).trans data.base)
  · exact (keepBefore 1 (by decide)).trans ((saved 1 (by decide)).trans data.brkReg)
  · exact (keepBefore 2 (by decide)).trans ((saved 2 (by decide)).trans data.top)
  · exact (top 257 (by decide)).trans data.brk
  · exact (top _ (by omega)).trans data.head
  · intro i hi
    exact (top _ (by omega)).trans (data.word i hi)

end LinftySVP.Layered.Main.Impl.Leaf
