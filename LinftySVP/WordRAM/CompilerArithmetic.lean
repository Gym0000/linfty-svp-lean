import LinftySVP.WordRAM.CompilerBinary

/-! # A complete arithmetic source-step call

The shared call charges private-register preparation and source-PC update as
well as the signed arithmetic. Callers need neither an empty register bank nor
a proof about the internal expression stack. All five integer operations use
this single implementation and certificate.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def arithmetic (op : Signed.Operation) (destination left right next : ℕ) : Body :=
  clearPrivate.seq ((binary op destination left right).seq (setNative sourcePC next))

def arithmeticWrites (op : Signed.Operation) (destination frontier finish : ℕ) : Finset ℕ :=
  resetWrites privateRegisters ∪ binaryWrites op destination frontier finish ∪ {ar sourcePC}

def arithmeticSource (op : Signed.Operation) (destination left right : ℕ) : SourceInstr :=
  match op with
  | .add => .add destination left right
  | .sub => .sub destination left right
  | .mul => .mul destination left right
  | .ediv => .ediv destination left right
  | .emod => .emod destination left right

theorem arithmetic_instruction (op : Signed.Operation) (destination left right next target tl nl : ℕ) :
    instruction (arithmeticSource op destination left right) next target tl nl =
      arithmetic op destination left right next := by cases op <;> rfl

set_option maxRecDepth 4000 in
theorem arithmetic_trace (op : Signed.Operation) (destination left right next cells L w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((arithmetic op destination left right next).code p q))
    (hi : MemoryInvariant cells source m)
    (hd : destination < cells) (hl : left < cells) (hr : right < cells)
    (hleft : Algorithm.bits (source left) ≤ L) (hright : Algorithm.bits (source right) ≤ L)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity)
    (harena : 3 * (m (ar 112) + op.allocation L) ≤ capacity)
    (hw : capacity < 2 ^ w) (hnext : next < 2 ^ w) :
    ∃ steps out,
      steps ≤ 1114 + op.work L ∧
      Trace w C capacity
        (arithmeticWrites op destination (m (ar 112)) (m (ar 112) + op.allocation L))
        p m steps q out ∧
      MemoryInvariant cells (source.update destination (op.eval (source left) (source right))) out ∧
      m (ar 112) ≤ out (ar 112) ∧ out (ar 112) ≤ m (ar 112) + op.allocation L ∧
      out (ar sourcePC) = next := by
  have hcClear := body_first hc
  have hcTail := body_second hc
  have hcBinary := body_first hcTail
  have hcNext := body_second hcTail
  have trClear := clearPrivate_trace w capacity p (p + clearPrivate.size) C hcClear m hi.one hm hreg
  let clean := resetMemory privateRegisters m
  have hiClean := reset_invariant cells source m hi
  have hfront : clean (ar 112) = m (ar 112) := reset_reserved m 112 (Or.inl (by decide))
  obtain ⟨n, result, hn, trBinary, hiResult, hflo, hfhi, _⟩ :=
    binary_trace op destination left right cells L w capacity (p + clearPrivate.size)
      (p + clearPrivate.size + (binary op destination left right).size) source clean C hcBinary hiClean
      (reset_registers_empty m hi.high_registers) hd hl hr hleft hright
      (trClear.bound hm) hreg htable (by rw [hfront]; exact harena) hw
  have hpc : ar sourcePC < capacity := by
    have h := hreg
    dsimp [ar, sourcePC, laneAddr] at h ⊢
    omega
  have trNext := set_native_trace w capacity _ q sourcePC next C hcNext result hiResult.one
    (trBinary.bound (trClear.bound hm)) hpc hnext
  let out := result.update (ar sourcePC) next
  have hfo : out (ar 112) = result (ar 112) := by
    simp [out, Finsupp.update_apply, ar_eq_ar, sourcePC]
  let writes := arithmeticWrites op destination (m (ar 112)) (m (ar 112) + op.allocation L)
  have hclear : resetWrites privateRegisters ⊆ writes := by
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hbinary : binaryWrites op destination (clean (ar 112))
      (clean (ar 112) + op.allocation L) ⊆ writes := by
    rw [hfront]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hnextWrites : {ar sourcePC} ⊆ writes := Finset.subset_union_right
  refine ⟨1091 + n + 2, out, by omega,
    ((trClear.weaken hclear).trans (trBinary.weaken hbinary)).trans (trNext.weaken hnextWrites),
    invariant_update cells sourcePC next _ result hiResult (by decide), ?_, ?_, ?_⟩
  · rw [hfo, ← hfront]
    exact hflo
  · rw [hfo, ← hfront]
    exact hfhi
  · simp [out]

end LinftySVP.WordRAM.Compiler
