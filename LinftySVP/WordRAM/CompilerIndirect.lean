import LinftySVP.WordRAM.CompilerRead

/-! # The source indirect load/store opcodes use the same bounded address read

Negative source addresses resolve to zero by `Int.toNat`. Native decoding is
used only after the source effective address has been bounded by `cells`.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem body_seq_assoc (a b c : Body) : (a.seq b).seq c = a.seq (b.seq c) := by
  cases a
  cases b
  cases c
  simp only [Body.seq, Nat.add_assoc, List.append_assoc]

theorem indirectLoad_body (destination address : ℕ) :
    indirectLoad destination address = (readAddress address).seq
      ((get pointer 0 1).seq (writePair destination 0 1)) := by
  simp only [indirectLoad, readAddress, readCell, writePair, body_seq_assoc]

theorem indirectStore_body (address value : ℕ) :
    indirectStore address value = (readAddress address).seq
      ((readCell secondPointer value).seq (put pointer 0 1)) := by
  simp only [indirectStore, readAddress, readCell, body_seq_assoc]

def indirectLoadWrites (destination : ℕ) : Finset ℕ :=
  addressWrites ∪ Memory.bank 0 1 ∪ ({ar pointer} ∪ Memory.tableCells tableBase destination)

theorem indirect_load_trace (destination address cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((indirectLoad destination address).code p q))
    (hi : MemoryInvariant cells source m) (hd : destination < cells) (ha : address < cells)
    (hea : (source address).toNat < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (hfront : 3 * m (ar 112) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity (indirectLoadWrites destination) p m
      (13 * (source address).toNat.bits.length + 27) q out ∧
      MemoryInvariant cells (source.update destination (source (source address).toNat)) out ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  rw [indirectLoad_body] at hc
  obtain ⟨addressed, tra, hia, hpa, hfa, hpca⟩ := read_address_trace address cells w capacity p
    (p + (readAddress address).size) source m C (body_first hc) hi ha hea hm hreg htable hfront hw
  have hcTail := body_second hc
  obtain ⟨loaded, trl, hil, hpair, _, hfl⟩ := source_get_trace cells (source address).toNat pointer
    0 1 w capacity _ _ source addressed C (body_first hcTail) hia hea hpa
      (by decide) (by decide) (tra.bound hm)
      (by
        intro a ha
        simp only [Memory.bank, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals dsimp [ar, ptr, len, laneAddr] at hreg ⊢; omega)
      (by decide)
  have hpair' : PairBounded 0 1 (Signed.Pair.encode (source (source address).toNat))
      (loaded (ar 112)) loaded := by rw [hfl]; exact hpair
  obtain ⟨out, trw, hiw, hfw, hpcw⟩ := write_pair_trace destination 0 1 cells w capacity _ q source
    loaded _ _ C (body_second hcTail) hil hd hpair' (Signed.Pair.canonical_encode _)
      (Signed.Pair.value_encode _) (by decide) (trl.bound (tra.bound hm)) hreg htable hw
  have hpcLoad : loaded (ar sourcePC) = addressed (ar sourcePC) :=
    bank_reserved 0 1 addressed loaded trl.outside sourcePC (by decide)
  have haw : addressWrites ⊆ indirectLoadWrites destination :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hlw : Memory.bank 0 1 ⊆ indirectLoadWrites destination :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hww : {ar pointer} ∪ Memory.tableCells tableBase destination ⊆ indirectLoadWrites destination :=
    Finset.subset_union_right
  refine ⟨out, ?_, hiw, hfw.trans (hfl.trans hfa), hpcw.trans (hpcLoad.trans hpca)⟩
  exact ((tra.weaken haw).trans (trl.weaken hlw)).trans (trw.weaken hww)

def indirectStoreWrites (effective : ℕ) : Finset ℕ :=
  addressWrites ∪ ({ar secondPointer} ∪ Memory.bank 0 1) ∪ Memory.tableCells tableBase effective

theorem indirect_store_trace (address value cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((indirectStore address value).code p q))
    (hi : MemoryInvariant cells source m) (ha : address < cells) (hv : value < cells)
    (hea : (source address).toNat < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (hfront : 3 * m (ar 112) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity (indirectStoreWrites (source address).toNat) p m
      (13 * (source address).toNat.bits.length + 27) q out ∧
      MemoryInvariant cells (source.update (source address).toNat (source value)) out ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  rw [indirectStore_body] at hc
  obtain ⟨addressed, tra, hia, hpa, hfa, hpca⟩ := read_address_trace address cells w capacity p
    (p + (readAddress address).size) source m C (body_first hc) hi ha hea hm hreg htable hfront hw
  have hcTail := body_second hc
  obtain ⟨loaded, trl, hil, hpair, hfl, hpcl⟩ := read_cell_trace secondPointer value cells w capacity
    _ _ source addressed C (body_first hcTail) hia (Or.inr rfl) hv (tra.bound hm) hreg htable hw
  have hpLoad : loaded (ar pointer) = (source address).toNat := by
    rw [trl.outside _ (by simp [pointer, secondPointer, Memory.bank, ptr, len, ar_eq_ar])]
    exact hpa
  have hpair' : PairBounded 0 1 (Signed.Pair.encode (source value)) (loaded (ar 112)) loaded := by
    rw [hfl]
    exact hpair
  have trw := Memory.store_trace tableBase pointer 0 1 (source address).toNat cells w capacity _ q C
    (body_second hcTail) loaded hpLoad hil.one hea htable (trl.bound (tra.bound hm))
  have hiw := invariant_after_store cells (source address).toNat 0 1 source loaded _ _ hil hea hpair'
    (Signed.Pair.canonical_encode _) (Signed.Pair.value_encode _)
  have haw : addressWrites ⊆ indirectStoreWrites (source address).toNat :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hlw : {ar secondPointer} ∪ Memory.bank 0 1 ⊆ indirectStoreWrites (source address).toNat :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hww : Memory.tableCells tableBase (source address).toNat ⊆ indirectStoreWrites (source address).toNat :=
    Finset.subset_union_right
  refine ⟨Memory.written tableBase (source address).toNat 0 1 loaded, ?_, hiw, ?_, ?_⟩
  · exact ((tra.weaken haw).trans (trl.weaken hlw)).trans (trw.weaken hww)
  · rw [written_register, hfl, hfa]
  · rw [written_register, hpcl, hpca]

end LinftySVP.WordRAM.Compiler
