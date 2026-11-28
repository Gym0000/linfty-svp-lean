import LinftySVP.Layered.Impl.Preprocess.Model

/-! Contiguous copies and physical packet fields used by the two call adapters. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit

abbrev Reg := Fin 256
abbrev addrWord := Gamma.InputSize.addressWord

theorem smallWord (w : Window) {z : ℤ} (h : bits z ≤ w.width) : bits z ≤ (w.env 0).width :=
  h.trans (by simp [Window.env]; omega)

def Read (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (h : i < xs.length), m (p+i) = xs[i]

theorem Read.congr {m u : Memory} {p xs} (h : Read m p xs)
    (same : ∀ i < xs.length, u (p+i) = m (p+i)) : Read u p xs :=
  fun i hi => (same i hi).trans (h i hi)

theorem read_cons {m : Memory} {p x xs} : Read m p (x::xs) ↔ m p = x ∧ Read m (p+1) xs := by
  constructor
  · intro h
    refine ⟨?_,fun i hi => ?_⟩
    · have e := h 0 (by simp)
      change m (p+0) = x at e
      simpa only [Nat.add_zero] using e
    · have e := h (i+1) (by simpa using hi)
      change m (p+(i+1)) = xs[i] at e
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using e
  · rintro ⟨hx,hs⟩ i hi
    cases i with
    | zero => simpa using hx
    | succ i => simpa [Nat.add_assoc,Nat.add_comm 1 i] using hs i (by simpa using hi)

theorem read_append {m : Memory} {p xs ys} :
    Read m p (xs++ys) ↔ Read m p xs ∧ Read m (p+xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by simp; omega)).trans (List.getElem_append_left hi),?_⟩
    intro i hi
    have tail := (h (xs.length+i) (by simpa using hi)).trans (List.getElem_append_right (Nat.le_add_right ..))
    simpa [Nat.add_assoc] using tail
  · rintro ⟨a,b⟩ i hi
    by_cases left : i < xs.length
    · rw [List.getElem_append_left left]; exact a i left
    · rw [List.getElem_append_right (by omega)]
      have bound : i-xs.length < ys.length := by simp at hi; omega
      simpa only [show p+xs.length+(i-xs.length) = p+i by omega] using b (i-xs.length) bound

theorem read_packet {w : Window} {m : Memory} {xs : List ℤ} (h : PacketData w xs m) :
    Read m (w.ptr+1) xs := h.word

theorem read_array {m : Memory} {p : ℕ} {xs : List ℤ} (h : Read m p xs) :
    IsArray p xs (Heap.slice (cellRange p xs.length) m) := by
  apply Heap.slice_congr
  intro i hi
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hj : j < xs.length := by omega
  simpa [hj] using h j hj

theorem bank_owned (w : Window) {i : ℕ} (hi : i < 258) : i ∈ footprint w :=
  Finset.mem_union_left _ (Finset.mem_range.mpr hi)

theorem cell_owned (w : Window) {i : ℕ} (lo : w.ptr ≤ i) (hi : i < w.hi) : i ∈ footprint w :=
  Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,hi⟩)

def scanRegs : Finset ℕ := Finset.Icc 3 256

theorem scan_owned (w : Window) : scanRegs ⊆ footprint w := by
  intro i hi
  exact bank_owned w (by have := (Finset.mem_Icc.mp hi).2; omega)

theorem scan_keeps {m u : Memory} (h : SameOutside scanRegs m u) {i : ℕ}
    (hi : i < 3 ∨ 256 < i) : u i = m i :=
  h i (by simp only [scanRegs,Finset.mem_Icc]; omega)

theorem packet_scan {w : Window} {xs : List ℤ} {m u : Memory}
    (packet : PacketData w xs m) (keep : SameOutside scanRegs m u) : PacketData w xs u := by
  have above := w.above
  refine ⟨(scan_keeps keep (Or.inl (by decide))).trans packet.base,
    (scan_keeps keep (Or.inl (by decide))).trans packet.brkReg,
    (scan_keeps keep (Or.inl (by decide))).trans packet.top,
    (scan_keeps keep (Or.inr (by decide))).trans packet.brk,packet.room,?_,?_⟩
  · rw [scan_keeps keep (Or.inr (by omega)), packet.head]
  · intro i hi
    rw [scan_keeps keep (Or.inr (by omega)), packet.word i hi]

/-- Scratch counters do not alias either copy interval. Overlapping copies
advance from the low end only when the destination precedes the source. -/
def copyRegs : Finset ℕ := {30,31,32,33,ctl}

def copyBody : Ops := [.load 33 30,.store 31 33,.add 30 30 9,.add 31 31 9,.sub 32 32 9]
def copyWords : Text := .whilePos 32 (block copyBody)
def copyCells (dst len : ℕ) := copyRegs ∪ cellRange dst len

structure Cursor (m : Memory) (src dst len : ℕ) : Prop where
  source : m 30 = src
  target : m 31 = dst
  count : m 32 = len
  one : m 9 = 1

private theorem body_run {w : Window} {m : Memory} {src dst len : ℕ} {x : ℤ}
    (h : Cursor m src dst (len+1)) (sv : m src = x)
    (ls : 257 < src) (ld : 257 < dst) (hs : src < w.hi) (hd : dst < w.hi)
    (hc : len+1 ≤ w.hi) (wx : bits x ≤ (w.env 0).width) :
    let u := evalBlock copyBody m
    Steps w (block copyBody) m u 5 ∧ SameOutside (copyCells dst 1) m u ∧
    Cursor u (src+1) (dst+1) len ∧ u dst = x := by
  obtain ⟨s,d,k,o⟩ := h
  have ws : addressBits src ≤ (w.env 0).width := addrWord w hs.le
  have wd : addressBits dst ≤ (w.env 0).width := addrWord w hd.le
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have sub : ((len+1 : ℕ) : ℤ)-1 = len := by omega
  have add (j : ℕ) : (j : ℤ)+1 = ((j+1 : ℕ) : ℤ) := by omega
  have wk' : bits ((len : ℤ)+1) ≤ (w.env 0).width := by rw [add]; exact addrWord w hc
  let u := evalBlock copyBody m
  have safe : safeBlock w copyBody m := by
    simp (disch := omega) [copyBody,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,s,d,k,o,sv,ws,wd,wk',w1,wx,
      show 9 ≠ dst by omega,show 30 ≠ dst by omega,show 31 ≠ dst by omega,show 32 ≠ dst by omega]
    <;> omega
  have written : writesIn (copyCells dst 1) copyBody m := by
    simp (disch := omega) [copyBody,copyCells,copyRegs,cellRange,writesIn,Named.Op.lower,
      bank,Op.writeAddress,Op.eval,Finsupp.update_apply,d]
  refine ⟨Steps.block _ safe,evalBlock_frame written,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp [u,copyBody,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,s,d,k,o,sv,sub,
    show dst ≠ 9 by omega,show dst ≠ 30 by omega,show dst ≠ 31 by omega,
    show dst ≠ 32 by omega,show 9 ≠ dst by omega,show 30 ≠ dst by omega,
    show 31 ≠ dst by omega,show 32 ≠ dst by omega]

theorem copy_run {w : Window} (xs : List ℤ) (wx : ∀ z ∈ xs, bits z ≤ (w.env 0).width)
    {m : Memory} {src dst : ℕ} (regs : Cursor m src dst xs.length) (data : Read m src xs)
    (ls : 257 < src) (ld : 257 < dst) (hs : src+xs.length ≤ w.hi) (hd : dst+xs.length ≤ w.hi)
    (sep : dst < src ∨ src+xs.length ≤ dst) :
    ∃ u, Steps w copyWords m u (8*xs.length+3) ∧
      SameOutside (copyCells dst xs.length) m u ∧ Read u dst xs := by
  induction xs generalizing m src dst with
  | nil =>
    have off : m 32 = 0 := regs.count
    have room : ctl < w.hi := by change 256 < w.hi; simp at hs; omega
    exact ⟨_,Steps.whileDone (by simp [off]) room (by change bits (m 32) ≤ _; rw [off]; exact Nat.zero_le _),
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by simp [copyRegs])) 1,
      fun i hi => by simp at hi⟩
  | cons x xs ih =>
    have sl : src+xs.length+1 ≤ w.hi := hs
    have dl : dst+xs.length+1 ≤ w.hi := hd
    have dist : dst < src ∨ src+xs.length+1 ≤ dst := sep
    obtain ⟨v,tail⟩ := read_cons.mp data
    obtain ⟨step,frame,next,head⟩ := body_run regs v ls ld (by omega) (by omega) (by omega) (wx x (by simp))
    let u := (evalBlock copyBody m).update ctl 1
    have keep : SameOutside (copyCells dst 1) m u :=
      frame.update (Finset.mem_union_left _ (by simp [copyRegs])) 1
    have read : Read u (src+1) xs := tail.congr (fun i hi => keep _ (by
      simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega))
    have cur : Cursor u (src+1) (dst+1) xs.length := by
      obtain ⟨a,b,c,d⟩ := next
      exact ⟨by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using a,by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using b,
        by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using c,by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using d⟩
    obtain ⟨last,rest,preserved,out⟩ := ih (fun z hz => wx z (List.mem_cons_of_mem _ hz))
      cur read (by omega) (by omega) (by omega) (by omega) (by omega)
    have pos : 0 < m 32 := by rw [regs.count]; simp
    have width : bits (m 32) ≤ (w.env 0).width := regs.count ▸ addrWord w (by simp; omega)
    refine ⟨last,?_,(keep.mono ?_).trans (preserved.mono ?_),read_cons.mpr ⟨?_,out⟩⟩
    · change Steps w copyWords m last (8*(xs.length+1)+3)
      rw [show 8*(xs.length+1)+3 = 1+5+2+(8*xs.length+3) by omega]
      exact Steps.whileMore pos (by (change 256 < w.hi; omega)) width step rest
    · intro i hi
      change i ∈ copyCells dst (xs.length+1)
      simp only [copyCells,Finset.mem_union,cellRange,Finset.mem_Ico] at hi ⊢
      exact hi.elim Or.inl (fun h => Or.inr ⟨by omega,by omega⟩)
    · intro i hi
      change i ∈ copyCells dst (xs.length+1)
      simp only [copyCells,Finset.mem_union,cellRange,Finset.mem_Ico] at hi ⊢
      exact hi.elim Or.inl (fun h => Or.inr ⟨by omega,by omega⟩)
    · rw [preserved dst (by simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega)]
      simpa [u,Finsupp.update_apply,show ctl = 256 from rfl,show dst ≠ 256 by omega] using head

end LinftySVP.Layered.Main.Impl.Preprocess
