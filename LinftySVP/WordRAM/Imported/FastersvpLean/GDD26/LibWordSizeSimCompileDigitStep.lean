import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileScalar
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop

/-! Executable carry/borrow kernels shared by addition and subtraction. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def digitStep (subtract : Bool) : Block :=
  if subtract then
    add 307 305 137 ⋙ sub 307 307 306 ⋙ sub 307 307 312 ⋙
      raw [.mod (ar 308) (ar 307) (ar 137), .div (ar 312) (ar 307) (ar 137),
        .sub (ar 312) oneReg (ar 312)] (by simp [Program.Deterministic])
  else add 307 305 306 ⋙ add 307 307 312 ⋙
    raw [.mod (ar 308) (ar 307) (ar 137), .div (ar 312) (ar 307) (ar 137)]
      (by simp [Program.Deterministic])

def digitStepFrame : Finset ℕ := {ar 307, ar 308, ar 312}

theorem sub_trace (w p q B d a b : ℕ) (C : Program)
    (hc : CallCodeAt C p ((sub d a b).code p q)) (W : Finset ℕ) (M : Memory)
    (hd : ar d ∈ W) (hb : ar d < B) (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 2 q (M.update (ar d) (M (ar a) - M (ar b))) := by
  apply raw_single_trace w p q B C _ _ hc W M _ (by simp [Ordinary])
  · rfl
  · exact usedCells_update_le _ _ _ _ hm hb
  · exact outside_update _ _ _ _ hd
  · simp [Finsupp.update_apply, one_ne_ar, ho]

theorem digit_step_trace (w p q B : ℕ) (subtract : Bool) (a b carry : ℕ) (C : Program)
    (hc : CallCodeAt C p ((digitStep subtract).code p q)) (M : Memory)
    (ha : M (ar 305) = a) (hb : M (ar 306) = b) (hcarry : M (ar 312) = carry)
    (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : 4 ≤ 2 ^ w) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : carry ≤ 1)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    let t := if subtract then a + 2 - b - carry else a + b + carry
    ∃ N, Trace w C B digitStepFrame p M (if subtract then 10 else 7) q N ∧
      N (ar 308) = t % 2 ∧ N (ar 312) = (if subtract then 1 - t / 2 else t / 2) := by
  let W := digitStepFrame
  have hbound (j : ℕ) (hj : j ≤ 344) : ar j < B := digitScratch_bound hB hj
  have hW (j : ℕ) (hj : j = 307 ∨ j = 308 ∨ j = 312) : ar j ∈ W := by
    simpa only [W, digitStepFrame, Finset.mem_insert, Finset.mem_singleton, ar_eq_ar] using hj
  have hone (R : Memory) (j v : ℕ) (h : R oneReg = 1) : (R.update (ar j) v) oneReg = 1 := by
    simp [Finsupp.update_apply, one_ne_ar, h]
  cases subtract with
  | false =>
      let R := M.update (ar 307) (a + b)
      let S := R.update (ar 307) (a + b + carry)
      have ht0 : Trace w C B W p M 2 (p + 2) R := by
        simpa only [ha, hb, add_length] using add_trace w p _ B 307 305 306 C
          (Block.codeAt_left hc) W M (hW _ (by simp)) (hbound _ (by omega)) hm ho (by rw [ha, hb]; omega)
      have hc1 := Block.codeAt_right (a := add 307 305 306) hc
      have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S := by
        simpa only [R, Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ↓reduceIte, hcarry, add_length] using
          add_trace w _ _ B 307 307 312 C (Block.codeAt_left hc1) W R (hW _ (by simp))
            (hbound _ (by omega)) (ht0.bound hm) (hone M _ _ ho)
            (by simp [R, Finsupp.update_apply, ar_eq_ar, hcarry]; omega)
      have ht2 := Block.raw_trace _ _ w _ q B C (Block.codeAt_right hc1) W
        (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> simp [Direct, W, digitStepFrame])
        (by intro j hj; simp only [W, digitStepFrame, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl <;> exact hbound _ (by omega)) S (ht1.bound (ht0.bound hm))
        (by simp [directMemory, Instr.exec, S, R, Finsupp.update_apply, one_ne_ar, ho])
      refine ⟨_, (ht0.trans ht1).trans ht2, ?_, ?_⟩
      all_goals simp [directMemory, Instr.exec, S, R, Finsupp.update_apply, ar_eq_ar, h2]
  | true =>
      let R := M.update (ar 307) (a + 2)
      let S := R.update (ar 307) (a + 2 - b)
      let T := S.update (ar 307) (a + 2 - b - carry)
      have ht0 : Trace w C B W p M 2 (p + 2) R := by
        simpa only [ha, h2, add_length] using add_trace w p _ B 307 305 137 C
          (Block.codeAt_left hc) W M (hW _ (by simp)) (hbound _ (by omega)) hm ho (by rw [ha, h2]; omega)
      have hc1 := Block.codeAt_right (a := add 307 305 137) hc
      have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S := by
        simpa only [R, Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ↓reduceIte, hb, add_length,
          show (sub 307 307 306).length = 2 from rfl] using
          sub_trace w _ _ B 307 307 306 C (Block.codeAt_left hc1) W R (hW _ (by simp))
            (hbound _ (by omega)) (ht0.bound hm) (hone M _ _ ho)
      have hc2 := Block.codeAt_right (a := sub 307 307 306) hc1
      have ht2 : Trace w C B W (p + 2 + 2) S 2 (p + 2 + 2 + 2) T := by
        change CallCodeAt C (p + 2 + 2) _ at hc2
        simpa only [S, R, Finsupp.update_apply, ar_eq_ar, Nat.reduceEqDiff, ↓reduceIte, hcarry,
          show (sub 307 307 312).length = 2 from rfl] using
          sub_trace w _ _ B 307 307 312 C (Block.codeAt_left hc2) W S (hW _ (by simp))
            (hbound _ (by omega)) (ht1.bound (ht0.bound hm)) (hone R _ _ (hone M _ _ ho))
      have ht3 := Block.raw_trace _ _ w _ q B C (Block.codeAt_right (a := sub 307 307 312) hc2) W
        (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> simp [Direct, W, digitStepFrame])
        (by intro j hj; simp only [W, digitStepFrame, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl <;> exact hbound _ (by omega)) T
        (ht2.bound (ht1.bound (ht0.bound hm)))
        (by simp [directMemory, Instr.exec, T, S, R, Finsupp.update_apply, one_ne_ar, ho])
      refine ⟨_, ((ht0.trans ht1).trans ht2).trans ht3, ?_, ?_⟩
      all_goals simp [directMemory, Instr.exec, T, S, R, Finsupp.update_apply, ar_eq_ar, h2,
        one_ne_ar, ho]

theorem subtraction_digit_balance (a b carry : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : carry ≤ 1) :
    let t := a + 2 - b - carry
    a + 2 * (1 - t / 2) = b + carry + t % 2 := by
  let t := a + 2 - b - carry
  change a + 2 * (1 - t / 2) = b + carry + t % 2
  omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
