import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductMachine
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair

/-! Exact physical accumulation of one schoolbook column, including carry. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def productMathFrame : Finset ℕ := {ar 327, ar 328, ar 329, ar 324}

theorem productMathFrame_sub (f n : ℕ) : productMathFrame ⊆ productColumnFrame f n := by
  intro a ha
  simp only [productMathFrame, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals exact productColumnFrame_register _ _ _ (by decide)

theorem product_math_trace (w p q B f i j a b r carry : ℕ) (C : Program)
    (hc : CallCodeAt C p (productMath.code p q)) (M : Memory)
    (hf : M (ar (ptr 2)) = f) (hi : M (ar 320) = i) (hj : M (ar 323) = j)
    (ha : M (ar 322) = a) (hb : M (ar 326) = b) (hcarry : M (ar 324) = carry)
    (hr : M (laneAddr 1 (f + (i + j))) = r) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + (i + j) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hr1 : r ≤ 1) (hc1 : carry ≤ 1)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) :
    let total := a * b + r + carry
    ∃ N, Trace w C B productMathFrame p M 15 q N ∧
      N (ar 327) = f + (i + j) ∧ N (ar 328) = total % 2 ∧ N (ar 324) = total / 2 := by
  let is : Program := [.add (ar 327) (ar 320) (ar 323), .add (ar 327) (ar (ptr 2)) (ar 327),
    .load (ar 328) (ar 327) 3 1, .mul (ar 329) (ar 322) (ar 326),
    .add (ar 329) (ar 329) (ar 328), .add (ar 329) (ar 329) (ar 324)]
  have hdet : is.Deterministic := by simp [is, Program.Deterministic]
  let tail := raw [.mod (ar 328) (ar 329) (ar 137), .div (ar 324) (ar 329) (ar 137)]
    (by simp [Program.Deterministic])
  have hc' : CallCodeAt C p (((atomicSeq is hdet) ⋙ tail).code p q) := by
    simpa only [productMath, is, atomicSeq, tail, add, load, mul, Block.seq,
      List.append_assoc, Nat.add_assoc] using hc
  have hbound : ∀ x ∈ productMathFrame, x < B := by
    intro x hx
    simp only [productMathFrame, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact digitScratch_bound hB (by omega)
  have ht0 := atomicSeq_trace w p _ B C is hdet (by simp [is]) (Block.codeAt_left hc') productMathFrame
    (by intro z hz; simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Direct, productMathFrame])
    (by simp [productMathFrame, one_ne_ar]) hbound M hm ho
  have hab : a * b ≤ 1 := by nlinarith
  have hw0 : i + j < 2 ^ w := by omega
  have hw1 : a * b < 2 ^ w := by omega
  have hw2 : a * b + r < 2 ^ w := by omega
  have hw3 : a * b + r + carry < 2 ^ w := by omega
  let R := ((M.update (ar 327) (f + (i + j))).update (ar 328) r).update (ar 329) (a * b + r + carry)
  have he : directMemory w M is = R := by
    change M (ar 204) = f at hf
    have haddr : 3 * (f + (i + j)) + 1 ≠ ar 327 := by dsimp [ar, laneAddr]; omega
    change M (3 * (f + (i + j)) + 1) = r at hr
    simp [is, R, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar, ptr, haddr, hi, hj, hf,
      ha, hb, hcarry, hr, Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2, Nat.mod_eq_of_lt hw3]
  rw [he] at ht0
  have ht1 := Block.raw_trace _ _ w _ q B C (Block.codeAt_right hc') productMathFrame
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [Direct, productMathFrame]) hbound R (ht0.bound hm)
    (by simp [directMemory, Instr.exec, R, Finsupp.update_apply, one_ne_ar, ho])
  refine ⟨_, ht0.trans ht1, ?_, ?_, ?_⟩
  all_goals simp [directMemory, Instr.exec, R, Finsupp.update_apply, ar_eq_ar, h2]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
