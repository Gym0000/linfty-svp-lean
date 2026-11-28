import LinftySVP.WordRAM.CompilerWrite

/-! # Actual signed literal construction and source-cell writeback -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem literal_frame (slot frontier count : ℕ) {m out : Machine.Memory}
    (hf : Outside (literalFrame slot frontier count) m out) : Memory.Frame frontier m out := by
  constructor
  · intro i
    apply hf
    simp only [literalFrame, literalWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, not_or]
    refine ⟨⟨⟨(ar_ne_lane _ 0 i (by decide)).symm,
      (ar_ne_lane _ 0 i (by decide)).symm⟩, ?_⟩,
      (ar_ne_lane _ 0 i (by decide)).symm, (ar_ne_lane _ 0 i (by decide)).symm⟩
    rintro ⟨j, _, he⟩
    dsimp [laneAddr] at he
    omega
  · intro i hi
    exact hf _ (literalFrame_off_below hi)

theorem invariant_after_literal (slot cells count : ℕ) (source : Algorithm.Memory)
    (m out : Machine.Memory) (hi : MemoryInvariant cells source m) (hs : slot < 50)
    (hf : Outside (literalFrame slot (m (ar 112)) count) m out)
    (hout : out (ar 112) = m (ar 112) + count) : MemoryInvariant cells source out := by
  have hframe := literal_frame slot (m (ar 112)) count hf
  have htwo : out (ar 137) = m (ar 137) := hf _
    (literalFrame_off_register _ _ _ _ ⟨by decide, by decide,
      by dsimp [ptr]; omega, by dsimp [len]; omega⟩)
  refine ⟨?_, (hf _ (literalFrame_off_one slot (m (ar 112)) count)).trans hi.one, htwo.trans hi.two,
    (hframe.2 0 hi.frontier_positive).trans hi.unit_digit, ?_, ?_⟩
  · exact hi.table.frame hframe (by omega)
  · rw [hout]
    exact lt_of_lt_of_le hi.frontier_positive (Nat.le_add_right _ _)
  · intro j hj
    rw [hf _ (literalFrame_off_register _ _ _ _ ⟨by omega, by omega,
      by dsimp [ptr]; omega, by dsimp [len]; omega⟩)]
    exact hi.high_registers j hj

def constantWrites (destination frontier : ℕ) (value : ℤ) : Finset ℕ :=
  literalFrame 0 frontier value.toNat.bits.length ∪
    literalFrame 1 (frontier + value.toNat.bits.length) (-value).toNat.bits.length ∪
    ({ar pointer} ∪ Memory.tableCells tableBase destination)

theorem constant_trace (destination cells w capacity p q : ℕ) (value : ℤ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((constant destination value).code p q))
    (hi : MemoryInvariant cells source m) (hd : destination < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (harena : 3 * (m (ar 112) + value.toNat.bits.length + (-value).toNat.bits.length) ≤ capacity)
    (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity (constantWrites destination (m (ar 112)) value) p m
      (6 * (value.toNat.bits.length + (-value).toNat.bits.length) + 17) q out ∧
      MemoryInvariant cells (source.update destination value) out ∧
      out (ar 112) = m (ar 112) + value.toNat.bits.length + (-value).toNat.bits.length ∧
      out (ar sourcePC) = m (ar sourcePC) := by
  have hc0 := body_first hc
  have hcTail := body_second hc
  have h300 : ar 300 < capacity := by
    have h := hreg
    dsimp [ar, laneAddr] at h ⊢
    omega
  obtain ⟨positive, trp, hpp, hpn, hpf, hpd⟩ := literal_trace w p _ capacity 0
    (m (ar 112)) value.toNat C hc0 m (by decide) rfl hi.one (by omega) hm h300 (by omega)
  have hip := invariant_after_literal 0 cells _ source m positive hi (by decide) trp.outside hpf
  obtain ⟨negative, trn, hnp, hnn, hnf, hnd⟩ := literal_trace w _ _ capacity 1
    (positive (ar 112)) (-value).toNat C (body_first hcTail) positive (by decide) rfl hip.one
      (by omega) (trp.bound hm) h300 (by omega)
  have hin := invariant_after_literal 1 cells _ source positive negative hip (by decide) trn.outside hnf
  have hpPtr : negative (ar (ptr 0)) = m (ar 112) :=
    (trn.outside _ (literalFrame_off_register _ _ _ _ (by decide))).trans hpp
  have hpLen : negative (ar (len 0)) = value.toNat.bits.length :=
    (trn.outside _ (literalFrame_off_register _ _ _ _ (by decide))).trans hpn
  have hpData : DigitsAt 1 value.toNat.bits (m (ar 112)) negative := by
    intro j hj
    rw [trn.outside _ (literalFrame_off_below (by omega))]
    exact hpd j hj
  have hpair : PairBounded 0 1 (Signed.Pair.encode value) (negative (ar 112)) negative := by
    refine ⟨⟨⟨m (ar 112), hpPtr, hpLen, hpData⟩, ⟨positive (ar 112), hnp, hnn, hnd⟩⟩, ?_, ?_⟩
    · rw [hpPtr]
      change m (ar 112) + value.toNat.bits.length ≤ negative (ar 112)
      omega
    · rw [hnp]
      change positive (ar 112) + (-value).toNat.bits.length ≤ negative (ar 112)
      omega
  obtain ⟨out, trw, hiw, hfw, hpcw⟩ := write_pair_trace destination 0 1 cells w capacity _ q source
    negative (Signed.Pair.encode value) value C (body_second hcTail) hin hd hpair
      (Signed.Pair.canonical_encode value) (Signed.Pair.value_encode value) (by decide)
      (trn.bound (trp.bound hm)) hreg htable hw
  let writes := constantWrites destination (m (ar 112)) value
  have hwp : literalFrame 0 (m (ar 112)) value.toNat.bits.length ⊆ writes :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hwn : literalFrame 1 (positive (ar 112)) (-value).toNat.bits.length ⊆ writes := by
    rw [hpf]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hww : {ar pointer} ∪ Memory.tableCells tableBase destination ⊆ writes :=
    Finset.subset_union_right
  refine ⟨out, ?_, hiw, by omega, ?_⟩
  · convert ((trp.weaken hwp).trans (trn.weaken hwn)).trans (trw.weaken hww) using 1
    omega
  · rw [hpcw, trn.outside _ (literalFrame_off_register _ _ _ sourcePC (by decide)),
      trp.outside _ (literalFrame_off_register _ _ _ sourcePC (by decide))]

end LinftySVP.WordRAM.Compiler
