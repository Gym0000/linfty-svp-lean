import LinftySVP.WordRAM.Signed
import LinftySVP.WordRAM.Width

/-! # One actual Word-RAM procedure for each signed arithmetic opcode

Only fixed source syntax selects the body. Signed operands are four runtime
magnitude descriptors. The same theorem supplies output representation, actual
instruction trace, local polynomial work and dense space for all five opcodes.
-/

noncomputable section

namespace LinftySVP.WordRAM.Signed

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def Operation.depth (op : Operation) : ℕ := max op.expression.positive.height op.expression.negative.height
def Operation.sourceBase (op : Operation) : ℕ := 101 + op.depth
def Operation.saved (op : Operation) : ℕ := 100 + op.depth
def Operation.factor (op : Operation) : ℕ := max op.expression.positive.factor op.expression.negative.factor
def Operation.width (op : Operation) (L : ℕ) : ℕ := op.factor * (L + 1)
def Operation.nodes (op : Operation) : ℕ := op.expression.positive.nodes + op.expression.negative.nodes
def Operation.allocation (op : Operation) (L : ℕ) : ℕ := op.nodes * Expr.allowance (op.width L)
def Operation.work (op : Operation) (L : ℕ) : ℕ := op.nodes * Expr.timeAllowance (op.width L) + 4

def Operation.block (op : Operation) : Block :=
  op.expression.positive.code op.sourceBase 0 ⋙ assign op.saved 2 ⋙
    op.expression.negative.code op.sourceBase 0

def Operation.writes (op : Operation) (f F : ℕ) : Finset ℕ :=
  expressionWrites 0 op.depth f F ∪ {ar (ptr op.saved), ar (len op.saved)}

/-- Representation uses separate positive and negative runtime magnitude
descriptors, with a canonical value certificate in the source statement. -/
def PairAt (positiveSlot negativeSlot : ℕ) (value : Pair) (m : Memory) : Prop :=
  (∃ p, m (ar (ptr positiveSlot)) = p ∧ m (ar (len positiveSlot)) = value.positive.bits.length ∧
    DigitsAt 1 value.positive.bits p m) ∧
  (∃ p, m (ar (ptr negativeSlot)) = p ∧ m (ar (len negativeSlot)) = value.negative.bits.length ∧
    DigitsAt 1 value.negative.bits p m)

private theorem save_environment (S slot : ℕ) (env : ℕ → ℕ) (f : ℕ) (m : Memory)
    (h : Environment S env f m) (hslot : slot < S) :
    Environment S env f ((m.update (ar (ptr slot)) (m (ar (ptr 2)))).update
      (ar (len slot)) (m (ar (len 2)))) := by
  intro i
  obtain ⟨p, hp, hn, hd, hspan⟩ := h i
  refine ⟨p, ?_, ?_, ?_, hspan⟩
  · rw [assign_preserves m slot 2 (ptr (S + i)) (by dsimp [ptr, len]; omega)]; exact hp
  · rw [assign_preserves m slot 2 (len (S + i)) (by dsimp [ptr, len]; omega)]; exact hn
  · intro j hj
    simpa only [Finsupp.update_apply, Ne.symm (ar_ne_lane _ 1 _ (by decide)), ↓reduceIte] using hd j hj

theorem operation_trace_spans (op : Operation) (env : ℕ → ℕ) (L w capacity f p q : ℕ)
    (C : Program) (hc : CallCodeAt C p (op.block.code p q)) (m : Memory)
    (henv : Environment op.sourceBase env f m)
    (hwidth : ∀ i, (env i).bits.length ≤ L)
    (hf : m (ar 112) = f) (htwo : m (ar 137) = 2) (ho : m oneReg = 1)
    (hm : usedCells m ≤ capacity) (hbank : ar (401 + 2 * op.depth) < capacity)
    (harena : 3 * (f + op.allocation L) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ steps out,
      steps ≤ op.work L ∧ Trace w C capacity (op.writes f (f + op.allocation L)) p m steps q out ∧
      PairAt op.saved 2 (op.expression.eval env) out ∧
      f ≤ out (ar 112) ∧ out (ar 112) ≤ f + op.allocation L ∧
      out (ar 137) = 2 ∧ out oneReg = 1 ∧
      Environment op.sourceBase env (out (ar 112)) out ∧
      out (ar (ptr op.saved)) + (op.expression.eval env).positive.bits.length ≤ out (ar 112) ∧
      out (ar (ptr 2)) + (op.expression.eval env).negative.bits.length ≤ out (ar 112) := by
  let a := op.expression.positive
  let b := op.expression.negative
  let Lw := op.width L
  let A := Expr.allowance Lw
  let F := f + op.allocation L
  let W := op.writes f F
  have haWidth : a.Width env Lw := (a.width_contract env L hwidth).mono
    (Nat.mul_le_mul_right (L + 1) (le_max_left ..))
  have hbWidth : b.Width env Lw := (b.width_contract env L hwidth).mono
    (Nat.mul_le_mul_right (L + 1) (le_max_right ..))
  have hsource : 100 + op.depth ≤ op.sourceBase := by dsimp [Operation.sourceBase]; omega
  have hcapExpanded : 3 * (f + a.nodes * A + b.nodes * A) ≤ capacity := by
    convert harena using 1 <;> dsimp [Operation.allocation, Operation.nodes, A, Lw, a, b] <;> ring
  obtain ⟨na, ma, va, hna, tra, hap, han, had, hspan, halo, hahi, ha2, hao, haenv⟩ :=
    expression_trace a env Lw op.sourceBase op.depth haWidth hsource 0 w capacity f p _ C m
      (by dsimp [a, Operation.depth]; omega) (Block.codeAt_left hc) henv hf htwo ho hm hbank
      (by change 3 * (f + a.nodes * A) ≤ capacity; omega) hw
  have htail := Block.codeAt_right (a := a.code op.sourceBase 0) hc
  have hsaveN : ar (len op.saved) ∈ W := Finset.mem_union_right _ (by simp)
  obtain ⟨trs, hsp, hsn⟩ := assign_trace_frame w capacity _ _ op.saved 2 C
    (Block.codeAt_left htail) ma W (Finset.mem_union_right _ (by simp)) hsaveN (by
      dsimp [Operation.saved, ar, ptr, len, laneAddr] at hbank ⊢; omega) (tra.bound hm) hao
  let ms := (ma.update (ar (ptr op.saved)) (ma (ar (ptr 2)))).update
    (ar (len op.saved)) (ma (ar (len 2)))
  have hsF : ms (ar 112) = ma (ar 112) := assign_preserves ma op.saved 2 112 (by
    dsimp [Operation.saved, ptr, len]; omega)
  have hs2 : ms (ar 137) = 2 := (assign_preserves ma op.saved 2 137 (by
    dsimp [Operation.saved, ptr, len]; omega)).trans ha2
  have hso : ms oneReg = 1 := by simp [ms, Finsupp.update_apply, one_ne_ar, hao]
  have hsEnv := save_environment op.sourceBase op.saved env _ ma haenv (by
    dsimp [Operation.saved, Operation.sourceBase]; omega)
  obtain ⟨nb, out, vb, hnb, trb, hbp, hbn, hbd, hbspan, hblo, hbhi, hb2, hbo, hbenv⟩ :=
    expression_trace b env Lw op.sourceBase op.depth hbWidth hsource 0 w capacity (ms (ar 112)) _ q C ms
      (by dsimp [b, Operation.depth]; omega) (Block.codeAt_right htail)
      (by rw [hsF]; exact hsEnv) rfl hs2 hso (trs.bound (tra.bound hm)) hbank (by
        rw [hsF]; change 3 * (ma (ar 112) + b.nodes * A) ≤ capacity
        change ma (ar 112) ≤ f + a.nodes * A at hahi
        omega) hw
  have hframeA : expressionWrites 0 op.depth f (f + a.nodes * Expr.allowance Lw) ⊆ W := by
    apply Finset.Subset.trans _ Finset.subset_union_left
    apply expressionWrites_mono le_rfl le_rfl le_rfl
    change f + a.nodes * A ≤ f + (a.nodes + b.nodes) * A
    rw [Nat.add_mul]; omega
  have hframeB : expressionWrites 0 op.depth (ms (ar 112))
      (ms (ar 112) + b.nodes * Expr.allowance Lw) ⊆ W := by
    apply Finset.Subset.trans _ Finset.subset_union_left
    apply expressionWrites_mono le_rfl le_rfl (by rw [hsF]; exact halo)
    rw [hsF]
    change ma (ar 112) + b.nodes * A ≤ f + (a.nodes + b.nodes) * A
    change ma (ar 112) ≤ f + a.nodes * A at hahi
    rw [Nat.add_mul]; omega
  have tr := ((tra.weaken hframeA).trans trs).trans (trb.weaken hframeB)
  have hsavedPtr : out (ar (ptr op.saved)) = va :=
    (trb.outside _ (expressionWrites_off_high (by dsimp [Operation.saved, ptr]; omega))).trans (hsp.trans hap)
  have hsavedLen : out (ar (len op.saved)) = (a.eval env).bits.length :=
    (trb.outside _ (expressionWrites_off_high (by dsimp [Operation.saved, len]; omega))).trans (hsn.trans han)
  have hsavedData : DigitsAt 1 (a.eval env).bits va out := by
    intro j hj
    rw [trb.outside _ (expressionWrites_off_below (by rw [hsF]; omega))]
    simpa [ms, Finsupp.update_apply, Ne.symm (ar_ne_lane _ 1 _ (by decide))] using had j hj
  refine ⟨na + 4 + nb, out, ?_, tr, ⟨⟨va, hsavedPtr, hsavedLen, hsavedData⟩,
    ⟨vb, hbp, hbn, hbd⟩⟩, ?_, ?_, hb2, hbo, hbenv, ?_, ?_⟩
  · change na + 4 + nb ≤ (a.nodes + b.nodes) * Expr.timeAllowance Lw + 4
    rw [Nat.add_mul]
    omega
  · rw [hsF] at hblo; omega
  · rw [hsF] at hbhi
    change out (ar 112) ≤ f + (a.nodes + b.nodes) * A
    change out (ar 112) ≤ ma (ar 112) + b.nodes * A at hbhi
    change ma (ar 112) ≤ f + a.nodes * A at hahi
    rw [Nat.add_mul]
    omega
  · rw [hsavedPtr]
    change va + (a.eval env).bits.length ≤ out (ar 112)
    rw [hsF] at hblo
    omega
  · rw [hbp]
    exact hbspan

end LinftySVP.WordRAM.Signed
