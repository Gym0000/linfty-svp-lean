import LinftySVP.WordRAM.CompilerOperations

/-! # Actual loading prefix shared by all signed binary source opcodes -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem get_size (native positive negative : ℕ) : (get native positive negative).size = 5 := rfl

def operandWrites (op : Signed.Operation) : Finset ℕ :=
  Memory.bank op.sourceBase (op.sourceBase + 1) ∪
    Memory.bank (op.sourceBase + 2) (op.sourceBase + 3) ∪ {ar pointer}

theorem source_bank_bounds (op : Signed.Operation) (offset : ℕ) (hoff : offset ≤ 2)
    (capacity : ℕ) (hcap : ar 751 < capacity) :
    (∀ a ∈ Memory.bank (op.sourceBase + offset) (op.sourceBase + offset + 1), a < capacity) ∧
    len (op.sourceBase + offset) < 752 ∧ len (op.sourceBase + offset + 1) < 752 := by
  have hd := operation_depth_bound op
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [Memory.bank, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals dsimp [ar, ptr, len, Signed.Operation.sourceBase, laneAddr] at *; omega
  · dsimp [len, Signed.Operation.sourceBase]; omega
  · dsimp [len, Signed.Operation.sourceBase]; omega

theorem source_bank_fresh (op : Signed.Operation) (offset : ℕ) :
    pointer ≠ ptr (op.sourceBase + offset) ∧ pointer ≠ len (op.sourceBase + offset) ∧
    pointer ≠ ptr (op.sourceBase + offset + 1) ∧ pointer ≠ len (op.sourceBase + offset + 1) := by
  dsimp [pointer, ptr, len, Signed.Operation.sourceBase]
  omega

theorem native_frontier (m : Machine.Memory) (value : ℕ) :
    (m.update (ar pointer) value) (ar 112) = m (ar 112) := by
  simp [Finsupp.update_apply, ar_eq_ar, pointer]

theorem operandWrites_off_pc (op : Signed.Operation) : ar sourcePC ∉ operandWrites op := by
  simp only [operandWrites, Finset.mem_union, Finset.mem_singleton, Memory.bank,
    Finset.mem_insert, ar_eq_ar]
  dsimp [sourcePC, pointer, ptr, len, Signed.Operation.sourceBase]
  omega

theorem binary_prefix_trace (op : Signed.Operation) (destination left right cells L w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((binary op destination left right).code p q))
    (hi : MemoryInvariant cells source m) (hempty : RegistersEmpty m)
    (hl : left < cells) (hr : right < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity (operandWrites op) p m 14 (p + 14) out ∧
      MemoryInvariant cells source out ∧
      Environment op.sourceBase (operandEnv (source left) (source right)) (m (ar 112)) out ∧
      out (ar 112) = m (ar 112) ∧
      CallCodeAt C (p + 14)
        ((op.body.seq ((setNative pointer destination).seq (put pointer op.saved 2))).code (p + 14) q) := by
  have hcl := body_first hc
  have hc2 := body_second hc
  have hcg := body_first hc2
  have hc3 := body_second hc2
  have hc4 := body_second hc3
  have hpointer : ar pointer < capacity := by
    have h := hreg
    dsimp [pointer, ar, laneAddr] at h ⊢
    omega
  have hlw : left < 2 ^ w := by dsimp [tableBase] at htable; omega
  have trl := set_native_trace w capacity p (p + 2) pointer left C hcl m hi.one hm hpointer hlw
  let ml := m.update (ar pointer) left
  have hil : MemoryInvariant cells source ml := invariant_update cells pointer left source m hi
    (by decide)
  have hbl := source_bank_bounds op 0 (by decide) capacity hreg
  obtain ⟨mxl, trxl, hixl, hpairl, hloadedl, hfxl⟩ :=
    source_get_trace cells left pointer op.sourceBase (op.sourceBase + 1) w capacity (p + 2) (p + 7)
      source ml C hcg hil hl (by simp [ml, Finsupp.update_apply]) (source_bank_fresh op 0)
      (by omega) (trl.bound hm) (by simpa using hbl.1) (by simpa using hbl.2)
  have trr := set_native_trace w capacity (p + 7) (p + 9) pointer right C (body_first hc3) mxl
    hixl.one (trxl.bound (trl.bound hm)) hpointer (by (dsimp [tableBase] at htable; omega))
  let mr := mxl.update (ar pointer) right
  have hir : MemoryInvariant cells source mr := invariant_update cells pointer right source mxl hixl
    (by decide)
  have hbr := source_bank_bounds op 2 (by decide) capacity hreg
  obtain ⟨out, trxr, hio, hpairr, hloadedr, hfxr⟩ :=
    source_get_trace cells right pointer (op.sourceBase + 2) (op.sourceBase + 3) w capacity
      (p + 9) (p + 14) source mr C (body_first hc4) hir hr (by simp [mr, Finsupp.update_apply])
      (by simpa only [Nat.add_assoc] using source_bank_fresh op 2) (by omega)
      (trr.bound (trxl.bound (trl.bound hm)))
      (by simpa only [Nat.add_assoc] using hbr.1) (by simpa only [Nat.add_assoc] using hbr.2)
  have hfront : out (ar 112) = m (ar 112) := by
    rw [hfxr, native_frontier, hfxl, native_frontier]
  have hpL : PairBounded op.sourceBase (op.sourceBase + 1) (Signed.Pair.encode (source left))
      (m (ar 112)) mxl := by simpa only [ml, native_frontier] using hpairl
  have hpL' := updated_pair_bounded op.sourceBase (op.sourceBase + 1) pointer right _ mxl _ hpL
    (source_bank_fresh op 0)
  have hpregs := bank_preserves_other trxr.outside
    (positive' := op.sourceBase) (negative' := op.sourceBase + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hleft := hpL'.frame_registers (Memory.frame_of_bank trxr.outside)
    hpregs.1 hpregs.2.1 hpregs.2.2.1 hpregs.2.2.2
  have hright : PairBounded (op.sourceBase + 2) (op.sourceBase + 3)
      (Signed.Pair.encode (source right)) (m (ar 112)) out := by
    simpa only [mr, native_frontier, hfxl, ml] using hpairr
  have hz0 : ∀ i, 4 ≤ i → m (ar (ptr (op.sourceBase + i))) = 0 ∧
      m (ar (len (op.sourceBase + i))) = 0 := by
    intro i _
    exact ⟨hempty _ (by dsimp [ptr, Signed.Operation.sourceBase]; omega),
      hempty _ (by dsimp [len, Signed.Operation.sourceBase]; omega)⟩
  have hz2 := bank_zero_tail op op.sourceBase (op.sourceBase + 1) ⟨by omega, by omega⟩
    ml mxl (updated_zero_tail op pointer left m (by decide) hz0) trxl.outside
  have hz4 := bank_zero_tail op (op.sourceBase + 2) (op.sourceBase + 3) ⟨by omega, by omega⟩
    mr out (updated_zero_tail op pointer right mxl (by decide) hz2) trxr.outside
  have hs1 : ({ar pointer} : Finset ℕ) ⊆ operandWrites op := Finset.subset_union_right
  have hs2 : Memory.bank op.sourceBase (op.sourceBase + 1) ⊆ operandWrites op := by
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hs4 : Memory.bank (op.sourceBase + 2) (op.sourceBase + 3) ⊆ operandWrites op := by
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have tr := (((trl.weaken hs1).trans (trxl.weaken hs2)).trans (trr.weaken hs1)).trans (trxr.weaken hs4)
  exact ⟨out, by simpa using tr, hio, environment_four op _ _ _ out hleft hright hz4, hfront,
    by simpa only [setNative_size, get_size, Nat.add_assoc] using body_second hc4⟩

end LinftySVP.WordRAM.Compiler
