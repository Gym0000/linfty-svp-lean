import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize

/-! Fixed boot setters, with arithmetic fit checked before each instruction. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine Block

def setsThen : List (ℕ × ℕ) → Block → Block
  | [], tail => tail
  | (d, v) :: rest, tail => set d v ⋙ setsThen rest tail

def setMemory (M : Memory) : List (ℕ × ℕ) → Memory
  | [] => M
  | (d, v) :: rest => setMemory (M.update (ar d) v) rest

theorem setsThen_codeAt (values : List (ℕ × ℕ)) (tail : Block)
    {C : Program} {p q : ℕ} (hc : CallCodeAt C p ((setsThen values tail).code p q)) :
    CallCodeAt C (p + 2 * values.length) (tail.code (p + 2 * values.length) q) := by
  induction values generalizing p with
  | nil => simpa only [setsThen, List.length_nil, Nat.mul_zero, Nat.add_zero] using hc
  | cons entry rest ih =>
      rcases entry with ⟨d, v⟩
      simpa only [set_length, List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_assoc, Nat.add_comm 2] using ih (Block.codeAt_right hc)

theorem setsThen_trace (w p q B : ℕ) (C : Program) (values : List (ℕ × ℕ)) (tail : Block)
    (hc : CallCodeAt C p ((setsThen values tail).code p q))
    (W : Finset ℕ) (M : Memory)
    (hwrite : ∀ e ∈ values, ar e.1 ∈ W ∧ ar e.1 < B ∧ e.2 < 2 ^ w)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M (2 * values.length) (p + 2 * values.length) (setMemory M values) := by
  induction values generalizing p M with
  | nil => simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, setMemory] using
      (Trace.nil p M : Trace w C B W p M 0 p M)
  | cons entry rest ih =>
      rcases entry with ⟨d, v⟩
      have hd := hwrite (d, v) (List.mem_cons_self ..)
      have ht := set_trace w p (p + 2) B d v C (Block.codeAt_left hc) W M
        hd.1 hd.2.1 hm ho hd.2.2
      have hnext := ih (p + 2) (Block.codeAt_right hc) (M.update (ar d) v)
        (by intro e he; exact hwrite e (List.mem_cons_of_mem _ he)) (ht.bound hm)
        (by simp [Finsupp.update_apply, one_ne_ar, ho])
      convert ht.trans hnext using 1 <;> simp only [List.length_cons, setMemory,
        Nat.mul_add, Nat.mul_one] <;> omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
