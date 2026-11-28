import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAddSubTrace

/-! A polynomial arithmetic interface allowing several fresh temporary arrays. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

def longAllocation (n : ℕ) : ℕ := 4 * n ^ 2 + 4

def longFrame (f n : ℕ) : Finset ℕ := arithFrame f (longAllocation n) ∪
  {ar (ptr 20), ar (len 20), ar (ptr 21), ar (len 21), ar (ptr 22), ar (len 22)}

theorem arithFrame_length_mono {f n m : ℕ} (hn : n ≤ m) : arithFrame f n ⊆ arithFrame f m := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · simp only [literalWrites, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by
          obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi; constructor <;> omega)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  · exact Finset.mem_union_right _ ha

def LongArithmeticTrace (op : Sim.Arithmetic) : Prop :=
  ∀ (w p q B vp vq f width : ℕ) (C : Program),
    CallCodeAt C p ((arithmetic op).code p q) →
    ∀ (xs ys : List Bool) (M : Memory),
    normalizeDigits xs = xs → normalizeDigits ys = ys →
    M (ar (ptr 0)) = vp → M (ar (len 0)) = xs.length → DigitsAt 1 xs vp M →
    M (ar (ptr 1)) = vq → M (ar (len 1)) = ys.length → DigitsAt 1 ys vq M →
    vp + xs.length ≤ f → vq + ys.length ≤ f →
    M (ar 112) = f → M (ar 131) = width → M (ar 137) = 2 → M oneReg = 1 →
    f + longAllocation (xs.length + ys.length + 1) < 2 ^ w → 4 ≤ 2 ^ w →
    usedCells M ≤ B → ar 344 < B → 3 * (f + longAllocation (xs.length + ys.length + 1)) ≤ B →
    let n := xs.length + ys.length + 1
    let zs := op.eval width xs ys
    ∃ nt N v, nt ≤ 256 * n ^ 3 + 256 ∧ Trace w C B (longFrame f n) p M nt q N ∧
      N (ar (ptr 2)) = v ∧ N (ar (len 2)) = zs.length ∧
      f ≤ N (ar 112) ∧ N (ar 112) ≤ f + longAllocation n ∧
      DigitsAt 1 zs v N ∧ v + zs.length ≤ N (ar 112) ∧ normalizeDigits zs = zs ∧ zs.length ≤ n

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
