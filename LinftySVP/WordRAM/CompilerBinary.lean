import LinftySVP.WordRAM.CompilerBinaryPrefix

/-! # One proved lowering rule for all five signed integer binary opcodes

The implementation executes the fixed compiler body: load two source cells,
evaluate the common signed expression, and write its canonical descriptors.
Its overhead depends on the operand width, and its allocation is appended to
the current digit frontier. There is no scan of earlier source instructions.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def binaryWrites (op : Signed.Operation) (destination frontier finish : ℕ) : Finset ℕ :=
  operandWrites op ∪ op.writes frontier finish ∪ Memory.tableCells tableBase destination

theorem signedWrites_off_reserved (op : Signed.Operation) (frontier finish r : ℕ)
    (hr : 345 ≤ r ∧ r < 400) : ar r ∉ op.writes frontier finish := by
  simp only [Signed.Operation.writes, Finset.mem_union, not_or]
  refine ⟨expressionWrites_off_saved (by omega), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]
  dsimp [ptr, len, Signed.Operation.saved]
  constructor <;> omega

theorem binaryWrites_off_pc (op : Signed.Operation) (destination frontier finish : ℕ) :
    ar sourcePC ∉ binaryWrites op destination frontier finish := by
  simp only [binaryWrites, Finset.mem_union, not_or]
  refine ⟨⟨operandWrites_off_pc op, signedWrites_off_reserved op frontier finish sourcePC (by decide)⟩, ?_⟩
  rintro he
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp he
  exact Memory.address_ne_ar _ _ _ _ he

theorem written_register (cell positive negative r : ℕ) (m : Machine.Memory) :
    Memory.written tableBase cell positive negative m (ar r) = m (ar r) := by
  apply Memory.written_outside
  rintro he
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp he
  exact Memory.address_ne_ar _ _ _ _ he

theorem binary_trace (op : Signed.Operation) (destination left right cells L w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((binary op destination left right).code p q))
    (hi : MemoryInvariant cells source m) (hempty : RegistersEmpty m)
    (hd : destination < cells) (hl : left < cells) (hr : right < cells)
    (hleft : Algorithm.bits (source left) ≤ L) (hright : Algorithm.bits (source right) ≤ L)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (harena : 3 * (m (ar 112) + op.allocation L) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ steps out,
      steps ≤ 21 + op.work L ∧
      Trace w C capacity (binaryWrites op destination (m (ar 112)) (m (ar 112) + op.allocation L))
        p m steps q out ∧
      MemoryInvariant cells (source.update destination (op.eval (source left) (source right))) out ∧
      m (ar 112) ≤ out (ar 112) ∧ out (ar 112) ≤ m (ar 112) + op.allocation L ∧
      out (ar sourcePC) = m (ar sourcePC) := by
  obtain ⟨loaded, trload, hiload, henv, hfront, hcTail⟩ :=
    binary_prefix_trace op destination left right cells L w capacity p q source m C hc hi hempty hl hr hm hreg htable hw
  have hcSet := body_first (body_second hcTail)
  have hcPut := body_second (body_second hcTail)
  have hregop : ar (401 + 2 * op.depth) < capacity := by
    have h := operation_register_bound op
    have hcap := hreg
    dsimp [ar, laneAddr] at hcap ⊢
    omega
  obtain ⟨n, result, hn, trOp, hpair, hflo, hfhi, htwo, hone, henvOut, hpositive, hnegative⟩ :=
    Signed.operation_trace_spans op (operandEnv (source left) (source right)) L w capacity (m (ar 112))
      (p + 14) (p + 14 + op.body.size) C (body_first hcTail) loaded henv
      (operandEnv_width _ _ L hleft hright) hfront hiload.two hiload.one (trload.bound hm) hregop harena hw
  have hiResult := invariant_after_signed op cells (m (ar 112)) (m (ar 112) + op.allocation L)
    source loaded result hiload hfront trOp.outside hflo htwo hone
  have hpointer : ar pointer < capacity := by
    have h := hreg
    dsimp [pointer, ar, laneAddr] at h ⊢
    omega
  have hdw : destination < 2 ^ w := by dsimp [tableBase] at htable; omega
  have trSet := set_native_trace w capacity (p + 14 + op.body.size) (p + 14 + op.body.size + 2)
    pointer destination C hcSet result hiResult.one (trOp.bound (trload.bound hm)) hpointer hdw
  let ready := result.update (ar pointer) destination
  have hiReady := invariant_update cells pointer destination source result hiResult (by decide)
  have hbounded : PairBounded op.saved 2 (op.expression.eval (operandEnv (source left) (source right)))
      (result (ar 112)) result := ⟨hpair, hpositive, hnegative⟩
  have hboundedReady := updated_pair_bounded op.saved 2 pointer destination _ result _ hbounded (by
    dsimp [pointer, ptr, len, Signed.Operation.saved]; omega)
  have hboundedReady' : PairBounded op.saved 2
      (op.expression.eval (operandEnv (source left) (source right))) (ready (ar 112)) ready := by
    simpa only [ready, native_frontier] using hboundedReady
  have hvalue : (op.expression.eval (operandEnv (source left) (source right))).value =
      op.eval (source left) (source right) := by
    simpa only [operandEnv_left, operandEnv_right, Signed.Pair.value_encode] using
      Signed.expression_value op (operandEnv (source left) (source right))
        (by rw [operandEnv_left]; exact Signed.Pair.canonical_encode _)
        (by rw [operandEnv_right]; exact Signed.Pair.canonical_encode _)
  have trPut := Memory.store_trace tableBase pointer op.saved 2 destination cells w capacity
    (p + 14 + op.body.size + 2) q C hcPut ready (by simp [ready, Finsupp.update_apply]) hiReady.one hd htable
    (trSet.bound (trOp.bound (trload.bound hm)))
  have hiOut := invariant_after_store cells destination op.saved 2 source ready _ _ hiReady hd
    hboundedReady' (Signed.expression_canonical op (operandEnv (source left) (source right))) hvalue
  let W := binaryWrites op destination (m (ar 112)) (m (ar 112) + op.allocation L)
  have hsLoad : operandWrites op ⊆ W := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hsOp : op.writes (m (ar 112)) (m (ar 112) + op.allocation L) ⊆ W :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hsSet : ({ar pointer} : Finset ℕ) ⊆ W :=
    Finset.Subset.trans Finset.subset_union_right hsLoad
  have hsPut : Memory.tableCells tableBase destination ⊆ W := Finset.subset_union_right
  have tr := (((trload.weaken hsLoad).trans (trOp.weaken hsOp)).trans (trSet.weaken hsSet)).trans (trPut.weaken hsPut)
  refine ⟨14 + n + 2 + 5, _, by omega, tr, hiOut, ?_, ?_, ?_⟩
  · rw [written_register, native_frontier]
    exact hflo
  · rw [written_register, native_frontier]
    exact hfhi
  · exact tr.outside _ (binaryWrites_off_pc op destination _ _)

end LinftySVP.WordRAM.Compiler
