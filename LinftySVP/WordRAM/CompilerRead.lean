import LinftySVP.WordRAM.CompilerWrite

/-! # Shared source-cell and indirect-address reads -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def readCell (native cell : ℕ) : Body := (setNative native cell).seq (get native 0 1)

theorem read_cell_trace (native cell cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((readCell native cell).code p q))
    (hi : MemoryInvariant cells source m) (hnative : native = pointer ∨ native = secondPointer)
    (hcell : cell < cells) (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity ({ar native} ∪ Memory.bank 0 1) p m 7 q out ∧
      MemoryInvariant cells source out ∧
      PairBounded 0 1 (Signed.Pair.encode (source cell)) (m (ar 112)) out ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  have hrange : 350 ≤ native ∧ native ≤ 351 := by
    rcases hnative with rfl | rfl <;> decide
  have hcapnative : ar native < capacity := by
    have h := hreg
    dsimp [ar, laneAddr] at h ⊢
    omega
  have trn := set_native_trace w capacity p (p + 2) native cell C (body_first hc) m hi.one
    hm hcapnative (by (dsimp [tableBase] at htable; omega))
  let ready := m.update (ar native) cell
  have hir := invariant_update cells native cell source m hi ⟨by omega, by omega, by omega⟩
  obtain ⟨out, trl, hio, hpair, _, hfront⟩ := source_get_trace cells cell native 0 1 w capacity
    (p + 2) q source ready C (body_second hc) hir hcell (by simp [ready])
      (by dsimp [ptr, len]; omega) (by decide) (trn.bound hm)
      (by
        intro a ha
        simp only [Memory.bank, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals dsimp [ar, ptr, len, laneAddr] at hreg ⊢; omega)
      (by decide)
  have hfr : ready (ar 112) = m (ar 112) := by
    simp [ready, Finsupp.update_apply, ar_eq_ar, show 112 ≠ native by omega]
  refine ⟨out, (trn.weaken Finset.subset_union_left).trans (trl.weaken Finset.subset_union_right),
    hio, by rw [hfr] at hpair; exact hpair, hfront.trans hfr, ?_⟩
  rw [bank_reserved 0 1 ready out trl.outside sourcePC (by decide)]
  simp [ready, Finsupp.update_apply, ar_eq_ar, sourcePC, show 345 ≠ native by omega]

theorem invariant_after_decode (cells : ℕ) (source : Algorithm.Memory)
    (m out : Machine.Memory) (hi : MemoryInvariant cells source m)
    (hf : Outside (decodeFrame pointer) m out) : MemoryInvariant cells source out := by
  have hfront : out (ar 112) = m (ar 112) := hf _ (decodeFrame_off_register (by decide))
  have hframe : Memory.Frame (m (ar 112)) m out :=
    ⟨fun i => hf _ (decodeFrame_off_lane _ _ _ (by decide)),
      fun i _ => hf _ (decodeFrame_off_lane _ _ _ (by decide))⟩
  refine ⟨?_, (hf _ (decodeFrame_off_one _)).trans hi.one,
    (hf _ (decodeFrame_off_register (by decide))).trans hi.two,
    (hf _ (decodeFrame_off_lane _ _ _ (by decide))).trans hi.unit_digit,
    by rw [hfront]; exact hi.frontier_positive, ?_⟩
  · rw [hfront]
    exact hi.table.frame hframe le_rfl
  · intro j hj
    rw [hf _ (decodeFrame_off_register (by dsimp [pointer]; omega))]
    exact hi.high_registers j hj

def readAddress (cell : ℕ) : Body := (readCell pointer cell).seq addressDecode

def addressWrites : Finset ℕ := {ar pointer} ∪ Memory.bank 0 1 ∪ decodeFrame pointer

theorem read_address_trace (cell cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((readAddress cell).code p q))
    (hi : MemoryInvariant cells source m) (hcell : cell < cells)
    (haddress : (source cell).toNat < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (hfront : 3 * m (ar 112) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity addressWrites p m
      (13 * (source cell).toNat.bits.length + 15) q out ∧
      MemoryInvariant cells source out ∧ out (ar pointer) = (source cell).toNat ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  obtain ⟨loaded, trl, hil, hpair, hfl, hpcl⟩ := read_cell_trace pointer cell cells w capacity p
    (p + (readCell pointer cell).size) source m C (body_first hc) hi (Or.inl rfl)
      hcell hm hreg htable hw
  obtain ⟨⟨⟨vp, hp, hn, hd⟩, _⟩, hspan, _⟩ := hpair
  have hspan' : vp + (source cell).toNat.bits.length ≤ m (ar 112) := by
    simpa only [hp, Signed.Pair.encode] using hspan
  have hcap344 : ar 344 < capacity := by
    have h := hreg
    dsimp [ar, laneAddr] at h ⊢
    omega
  have hcapPointer : ar pointer < capacity := by
    have h := hreg
    dsimp [ar, pointer, laneAddr] at h ⊢
    omega
  obtain ⟨out, trd, hv⟩ := decode_trace w _ q capacity 0 pointer vp C (body_second hc)
    (source cell).toNat.bits loaded (by decide) (by decide) hp hn hd hil.one
      (by omega) (by simp only [bitsToNat_bits]; dsimp [tableBase] at htable; omega)
      (trl.bound hm) hcap344 hcapPointer
  refine ⟨out, ?_, invariant_after_decode cells source loaded out hil trd.outside,
    by simpa only [bitsToNat_bits] using hv, ?_, ?_⟩
  · have hlw : {ar pointer} ∪ Memory.bank 0 1 ⊆ addressWrites := Finset.subset_union_left
    convert (trl.weaken hlw).trans (trd.weaken Finset.subset_union_right) using 1
    omega
  · rw [trd.outside _ (decodeFrame_off_register (by decide)), hfl]
  · rw [trd.outside _ (decodeFrame_off_register (by decide)), hpcl]

end LinftySVP.WordRAM.Compiler
