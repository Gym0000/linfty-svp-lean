import LinftySVP.WordRAM.CompilerBinary

/-! # Shared seven-instruction source-cell writeback -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def writePair (destination positive negative : ℕ) : Body :=
  (setNative pointer destination).seq (put pointer positive negative)

theorem write_pair_trace (destination positive negative cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (pair : Signed.Pair) (value : ℤ)
    (C : Program) (hc : CallCodeAt C p ((writePair destination positive negative).code p q))
    (hi : MemoryInvariant cells source m) (hd : destination < cells)
    (hp : PairBounded positive negative pair (m (ar 112)) m)
    (hcanonical : pair.Canonical) (hvalue : pair.value = value)
    (hfresh : pointer ≠ ptr positive ∧ pointer ≠ len positive ∧
      pointer ≠ ptr negative ∧ pointer ≠ len negative)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity ({ar pointer} ∪ Memory.tableCells tableBase destination)
      p m 7 q out ∧ MemoryInvariant cells (source.update destination value) out ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  have hcp := body_first hc
  have hpointer : ar pointer < capacity := by
    have h := hreg
    dsimp [ar, pointer, laneAddr] at h ⊢
    omega
  have hdw : destination < 2 ^ w := by dsimp [tableBase] at htable; omega
  have trp := set_native_trace w capacity p (p + 2) pointer destination C hcp m hi.one hm hpointer hdw
  let ready := m.update (ar pointer) destination
  have hir := invariant_update cells pointer destination source m hi (by decide)
  have hfront : ready (ar 112) = m (ar 112) := by
    simp [ready, Finsupp.update_apply, ar_eq_ar, pointer]
  have hpr : PairBounded positive negative pair (ready (ar 112)) ready := by
    rw [hfront]
    exact updated_pair_bounded positive negative pointer destination _ m pair hp hfresh
  have trw := Memory.store_trace tableBase pointer positive negative destination cells w capacity
    (p + 2) q C (body_second hc) ready (by simp [ready]) hir.one hd htable (trp.bound hm)
  refine ⟨Memory.written tableBase destination positive negative ready,
    (trp.weaken Finset.subset_union_left).trans (trw.weaken Finset.subset_union_right),
    invariant_after_store cells destination positive negative source ready pair value hir hd hpr
      hcanonical hvalue, ?_, ?_⟩
  · rw [written_register, hfront]
  · rw [written_register]
    simp [ready, Finsupp.update_apply, ar_eq_ar, pointer, sourcePC]

end LinftySVP.WordRAM.Compiler
