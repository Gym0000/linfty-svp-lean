import LinftySVP.WordRAM.CompilerInvariant
import LinftySVP.WordRAM.CompilerOperands

/-! # Local certified operations used by the shared source-instruction compiler -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem body_first {C : Program} {p q : ℕ} {a b : Body}
    (hc : CallCodeAt C p ((a.seq b).code p q)) : CallCodeAt C p (a.code p (p + a.size)) := by
  intro j hj
  have h := hc j (by simp only [Body.seq, List.length_append, a.sized, b.sized] at *; omega)
  simpa only [Body.seq, List.getElem?_append_left hj] using h

theorem body_second {C : Program} {p q : ℕ} {a b : Body}
    (hc : CallCodeAt C p ((a.seq b).code p q)) : CallCodeAt C (p + a.size) (b.code (p + a.size) q) := by
  intro j hj
  have h := hc (a.size + j) (by simp only [Body.seq, List.length_append, a.sized, b.sized] at *; omega)
  change C[p + (a.size + j)]? = (a.code p (p + a.size) ++ b.code (p + a.size) q)[a.size + j]? at h
  rw [List.getElem?_append_right (by rw [a.sized]; omega), a.sized, Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_assoc] using h

theorem register_update_frame (frontier r value : ℕ) (m : Machine.Memory) :
    Memory.Frame frontier m (m.update (ar r) value) := by
  constructor
  · intro i
    simp [Finsupp.update_apply, Ne.symm (ar_ne_lane r 0 i (by decide))]
  · intro i hi
    simp [Finsupp.update_apply, Ne.symm (ar_ne_lane r 1 i (by decide))]

theorem invariant_update (cells r value : ℕ) (source : Algorithm.Memory) (m : Machine.Memory)
    (h : MemoryInvariant cells source m) (hr : r ≠ 112 ∧ r ≠ 137 ∧ r < 752) :
    MemoryInvariant cells source (m.update (ar r) value) := by
  have hf : (m.update (ar r) value) (ar 112) = m (ar 112) := by
    simp [Finsupp.update_apply, ar_eq_ar, Ne.symm hr.1]
  refine ⟨?_, by simp [Finsupp.update_apply, one_ne_ar, h.one], ?_, ?_, ?_, ?_⟩
  · rw [hf]
    exact h.table.frame (register_update_frame _ _ _ _) le_rfl
  · simpa [Finsupp.update_apply, ar_eq_ar, Ne.symm hr.2.1] using h.two
  · simpa [Finsupp.update_apply, Ne.symm (ar_ne_lane r 1 0 (by decide))] using h.unit_digit
  · rw [hf]
    exact h.frontier_positive
  · intro j hj
    rw [Finsupp.update_apply, ite_eq_right (by intro he; have hh := (ar_eq_ar j r).mp he; omega)]
    exact h.high_registers j hj

theorem set_native_trace (w capacity p q r value : ℕ) (C : Program)
    (hc : CallCodeAt C p ((setNative r value).code p q)) (m : Machine.Memory)
    (ho : m oneReg = 1) (hm : usedCells m ≤ capacity) (hr : ar r < capacity)
    (hv : value < 2 ^ w) :
    Trace w C capacity {ar r} p m 2 q (m.update (ar r) value) :=
  set_trace w p q capacity r value C hc {ar r} m (by simp) hr hm ho hv

theorem bank_reserved (positive negative : ℕ) (m out : Machine.Memory)
    (h : Outside (Memory.bank positive negative) m out) (r : ℕ)
    (hr : r ≠ ptr positive ∧ r ≠ len positive ∧ r ≠ ptr negative ∧ r ≠ len negative) :
    out (ar r) = m (ar r) := by
  apply h
  simp only [Memory.bank, Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]
  exact hr

theorem invariant_after_bank (cells positive negative : ℕ) (source : Algorithm.Memory)
    (m out : Machine.Memory) (h : MemoryInvariant cells source m)
    (hf : Outside (Memory.bank positive negative) m out)
    (hsmall : len positive < 752 ∧ len negative < 752)
    (hlarge : 200 ≤ ptr positive ∧ 200 ≤ ptr negative) :
    MemoryInvariant cells source out := by
  have hptrlen (slot : ℕ) : ptr slot < len slot := by dsimp [ptr, len]; omega
  have hpLen : 200 ≤ len positive := by dsimp [len]; omega
  have hnLen : 200 ≤ len negative := by dsimp [len]; omega
  have hreserved (r : ℕ) (hr : r < 200) : out (ar r) = m (ar r) :=
    bank_reserved positive negative m out hf r ⟨by omega, by omega, by omega, by omega⟩
  have hfront := hreserved 112 (by decide)
  have hframe := Memory.frame_of_bank (frontier := m (ar 112)) hf
  refine ⟨?_, ?_, ?_, ?_, by rw [hfront]; exact h.frontier_positive, ?_⟩
  · rw [hfront]
    exact h.table.frame hframe le_rfl
  · rw [hf oneReg (by simp [Memory.bank, one_ne_ar])]
    exact h.one
  · rw [hreserved 137 (by decide)]
    exact h.two
  · rw [hframe.2 0 h.frontier_positive]
    exact h.unit_digit
  · intro j hj
    rw [bank_reserved positive negative m out hf j ⟨by have := hptrlen positive; omega,
      by omega, by have := hptrlen negative; omega, by omega⟩]
    exact h.high_registers j hj

theorem invariant_after_signed (op : Signed.Operation) (cells frontier finish : ℕ)
    (source : Algorithm.Memory) (m out : Machine.Memory)
    (h : MemoryInvariant cells source m) (hfront : m (ar 112) = frontier)
    (hframe : Outside (op.writes frontier finish) m out)
    (hmono : frontier ≤ out (ar 112)) (htwo : out (ar 137) = 2) (hone : out oneReg = 1) :
    MemoryInvariant cells source out := by
  have hmemoryFrame := Memory.frame_of_signedWrites hframe
  have hfpos : 0 < frontier := by rw [← hfront]; exact h.frontier_positive
  have htable : Memory.Represents tableBase cells frontier source m := by
    rw [← hfront]
    exact h.table
  refine ⟨htable.frame hmemoryFrame hmono, hone, htwo, ?_, lt_of_lt_of_le hfpos hmono, ?_⟩
  · rw [hmemoryFrame.2 0 hfpos]
    exact h.unit_digit
  · intro j hj
    have hD := operation_depth_bound op
    have hoff : ar j ∉ op.writes frontier finish := by
      simp only [Signed.Operation.writes, Finset.mem_union, not_or]
      refine ⟨expressionWrites_off_high (by omega), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]
      dsimp [ptr, len, Signed.Operation.saved]
      constructor <;> omega
    rw [hframe _ hoff]
    exact h.high_registers j hj

theorem invariant_after_store (cells cell positive negative : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (value : Signed.Pair) (z : ℤ)
    (h : MemoryInvariant cells source m) (hc : cell < cells)
    (hpair : PairBounded positive negative value (m (ar 112)) m)
    (hcanonical : value.Canonical) (hz : value.value = z) :
    MemoryInvariant cells (source.update cell z) (Memory.written tableBase cell positive negative m) := by
  have hnative (r : ℕ) : Memory.written tableBase cell positive negative m (ar r) = m (ar r) := by
    apply Memory.written_outside
    rintro he
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp he
    exact Memory.address_ne_ar _ _ _ r he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnative 112]
    exact Memory.written_represents h.table hc hpair.1 hcanonical hz hpair.2.1 hpair.2.2
  · have hnon : oneReg ∉ Memory.tableCells tableBase cell := by
      rintro he
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp he
      dsimp [Memory.address, oneReg, laneAddr] at he
      omega
    rw [Memory.written_outside _ _ _ _ m _ hnon]
    exact h.one
  · rw [hnative 137]
    exact h.two
  · rw [Memory.written_digits]
    exact h.unit_digit
  · rw [hnative 112]
    exact h.frontier_positive
  · intro j hj
    rw [hnative j]
    exact h.high_registers j hj

theorem source_get_trace (cells cell native positive negative w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory)
    (C : Program) (hc : CallCodeAt C p ((get native positive negative).code p q))
    (hi : MemoryInvariant cells source m) (hcell : cell < cells)
    (hptr : m (ar native) = cell)
    (hfresh : native ≠ ptr positive ∧ native ≠ len positive ∧ native ≠ ptr negative ∧ native ≠ len negative)
    (hslots : positive ≠ negative) (hused : usedCells m ≤ capacity)
    (hcap : ∀ a ∈ Memory.bank positive negative, a < capacity)
    (hsmall : len positive < 752 ∧ len negative < 752) :
    ∃ out, Trace w C capacity (Memory.bank positive negative) p m 5 q out ∧
      MemoryInvariant cells source out ∧
      PairBounded positive negative (Signed.Pair.encode (source cell)) (m (ar 112)) out ∧
      Memory.Loaded tableBase cell positive negative m out ∧ out (ar 112) = m (ar 112) := by
  obtain ⟨out, tr, hp0, hp1, hp2, hp3⟩ := Memory.load_trace tableBase native positive negative cell w capacity p q C hc m
    hptr hi.one hfresh hslots hused hcap
  have hloaded : Memory.Loaded tableBase cell positive negative m out :=
    ⟨hp0, hp1, hp2, hp3, tr.outside⟩
  refine ⟨out, tr, invariant_after_bank cells positive negative source m out hi tr.outside hsmall
    ⟨by dsimp [ptr]; omega, by dsimp [ptr]; omega⟩,
    loaded_pair_bounded tableBase cell positive negative (m (ar 112)) m out _ (hi.table.1 cell hcell) hloaded,
    hloaded, ?_⟩
  exact bank_reserved positive negative m out tr.outside 112
    ⟨by dsimp [ptr]; omega, by dsimp [len]; omega, by dsimp [ptr]; omega, by dsimp [len]; omega⟩

theorem updated_pair_bounded (positive negative native value frontier : ℕ)
    (m : Machine.Memory) (pair : Signed.Pair) (h : PairBounded positive negative pair frontier m)
    (hfresh : native ≠ ptr positive ∧ native ≠ len positive ∧ native ≠ ptr negative ∧ native ≠ len negative) :
    PairBounded positive negative pair frontier (m.update (ar native) value) := by
  apply h.frame_registers (register_update_frame frontier native value m)
  all_goals simp [Finsupp.update_apply, ar_eq_ar, Ne.symm hfresh.1, Ne.symm hfresh.2.1,
    Ne.symm hfresh.2.2.1, Ne.symm hfresh.2.2.2]

theorem updated_zero_tail (op : Signed.Operation) (native value : ℕ) (m : Machine.Memory)
    (hsmall : native < 352)
    (h : ∀ i, 4 ≤ i → m (ar (ptr (op.sourceBase + i))) = 0 ∧ m (ar (len (op.sourceBase + i))) = 0) :
    ∀ i, 4 ≤ i → (m.update (ar native) value) (ar (ptr (op.sourceBase + i))) = 0 ∧
      (m.update (ar native) value) (ar (len (op.sourceBase + i))) = 0 := by
  intro i hi
  have hp : ptr (op.sourceBase + i) ≠ native := by dsimp [ptr, Signed.Operation.sourceBase]; omega
  have hn : len (op.sourceBase + i) ≠ native := by dsimp [len, Signed.Operation.sourceBase]; omega
  simpa [Finsupp.update_apply, ar_eq_ar, hp, hn] using h i hi

end LinftySVP.WordRAM.Compiler
