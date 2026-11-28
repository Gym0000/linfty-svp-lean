import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAddSubTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSliceNonempty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDigitStep
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeEmpty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFinish
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLongArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDivisionArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileCompareBody
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSetList
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair

/-!
# A closed, charged multiword arithmetic kernel

The bodies below are fixed instruction text. They read runtime descriptors and
iterate over arbitrary-length binary arrays. Physical words store bits, lengths
and addresses; no whole represented operand is squeezed into one physical word.

All range, scratch and allocation facts of the imported arithmetic are collected
at this boundary. Full addition and multiplication are exported, not modular
low-word arithmetic. A bounded contiguous bump arena avoids historical-log scans.
-/

noncomputable section

namespace LinftySVP.WordRAM.Multiword

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

inductive Operation where
  | add | sub | mul | div | mod
  deriving DecidableEq

def Operation.eval : Operation → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .mod => (· % ·)

def Operation.block : Operation → Block
  | .add => addSub false 0 1 2
  | .sub => addSub true 0 1 2
  | .mul => product 0 1 2
  | .div => quotientRemainder false 0 1 2
  | .mod => quotientRemainder true 0 1 2

/-- One source primitive needs at most this many fresh digit cells. -/
def allocation (length : ℕ) : ℕ := longAllocation length

/-- Uniform local envelope for all five operations. -/
def work (length : ℕ) : ℕ := 512 * length ^ 3 + 512

/-- Runtime operands and permanent kernel registers. Metadata and digit arrays
are disjoint from the fresh bump allocation because both operands end at `frontier`.
All physical address and scratch bounds follow from `capacity_fits`. -/
structure Inputs (w capacity frontier : ℕ) (xs ys : List Bool) (m : Memory) : Prop where
  canonical_left : normalizeDigits xs = xs
  canonical_right : normalizeDigits ys = ys
  left : ∃ p, m (ar (ptr 0)) = p ∧ m (ar (len 0)) = xs.length ∧
    DigitsAt 1 xs p m ∧ p + xs.length ≤ frontier
  right : ∃ p, m (ar (ptr 1)) = p ∧ m (ar (len 1)) = ys.length ∧
    DigitsAt 1 ys p m ∧ p + ys.length ≤ frontier
  frontier_value : m (ar 112) = frontier
  two : m (ar 137) = 2
  one : m oneReg = 1
  memory : usedCells m ≤ capacity
  scratch : ar 344 < capacity
  arena : 3 * (frontier + allocation (xs.length + ys.length + 1)) ≤ capacity
  capacity_fits : capacity < 2 ^ w

private theorem full_add_result (xs ys : List Bool) (n : ℕ)
    (hx : xs.length < n) (hy : ys.length < n) :
    arithResult false xs ys n = (bitsToNat xs + bitsToNat ys).bits := by
  simp only [arithResult, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    normalizeDigits_eq_bits, arithDigits_add_value xs ys n hx hy]

private theorem full_sub_result (xs ys : List Bool) (n : ℕ)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    arithResult true xs ys n = (bitsToNat xs - bitsToNat ys).bits := by
  rw [arithResult_sub xs ys n hx hy]
  have h := FasterSVP.GDD26.WordRAM.LibWordSize.Sim.truncatedSub_value xs ys
  have hc : normalizeDigits (FasterSVP.GDD26.WordRAM.LibWordSize.Sim.truncatedSub xs ys) =
      FasterSVP.GDD26.WordRAM.LibWordSize.Sim.truncatedSub xs ys := by
    dsimp [FasterSVP.GDD26.WordRAM.LibWordSize.Sim.truncatedSub]
    split_ifs <;> simp [normalizeDigits_eq_bits, bitsToNat_bits, bitsToNat]
  rw [normalizeDigits_eq_bits, h] at hc
  exact hc.symm

/-- The same public kernel contract covers unbounded addition, truncated
natural subtraction, multiplication, division and remainder (including zero
divisors). Every witness is a trace of actual existing Word-RAM instructions. -/
theorem operation_trace (op : Operation) (w capacity frontier p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (op.block.code p q)) (xs ys : List Bool) (m : Memory)
    (hi : Inputs w capacity frontier xs ys m) :
    let n := xs.length + ys.length + 1
    let zs := (op.eval (bitsToNat xs) (bitsToNat ys)).bits
    ∃ steps out result,
      steps ≤ work n ∧ Trace w C capacity (longFrame frontier n) p m steps q out ∧
      out (ar (ptr 2)) = result ∧ out (ar (len 2)) = zs.length ∧
      DigitsAt 1 zs result out ∧ result + zs.length ≤ out (ar 112) ∧
      frontier ≤ out (ar 112) ∧ out (ar 112) ≤ frontier + allocation n ∧ zs.length ≤ n := by
  obtain ⟨vp, hp, hn, hd, hx⟩ := hi.left
  obtain ⟨vq, hqp, hqn, hqd, hy⟩ := hi.right
  let n := xs.length + ys.length + 1
  let small := max xs.length ys.length + 1
  change ∃ steps out result, steps ≤ work n ∧
    Trace w C capacity (longFrame frontier n) p m steps q out ∧
    out (ar (ptr 2)) = result ∧
    out (ar (len 2)) = (op.eval (bitsToNat xs) (bitsToNat ys)).bits.length ∧
    DigitsAt 1 (op.eval (bitsToNat xs) (bitsToNat ys)).bits result out ∧
    result + (op.eval (bitsToNat xs) (bitsToNat ys)).bits.length ≤ out (ar 112) ∧
    frontier ≤ out (ar 112) ∧ out (ar 112) ≤ frontier + longAllocation n ∧
    (op.eval (bitsToNat xs) (bitsToNat ys)).bits.length ≤ n
  have hcapacity := hi.capacity_fits
  have harena : 3 * (frontier + longAllocation n) ≤ capacity := hi.arena
  have hsmall : small ≤ n := by dsimp [small, n]; omega
  have hnA : n ≤ longAllocation n := by
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) n
    dsimp [longAllocation]; omega
  have hbound : frontier + longAllocation n < 2 ^ w := by
    have hh := hi.arena
    change 3 * (frontier + longAllocation n) ≤ capacity at hh
    omega
  have hw4 : 4 ≤ 2 ^ w := by
    have hh := hi.scratch
    dsimp [ar, laneAddr] at hh
    omega
  have htime_small {steps : ℕ} (ht : steps ≤ 47 * small + 38) : steps ≤ work n := by
    have hp := Nat.le_self_pow (by decide : 3 ≠ 0) n
    dsimp [work]; omega
  cases op with
  | add =>
    dsimp only [Operation.eval]
    obtain ⟨steps, out, ht, tr, hout, hlen, hf, hdigits⟩ :=
      addSub_trace w p q capacity vp vq frontier false C hc xs ys m hp hn hd hqp hqn hqd hx hy
        hi.frontier_value hi.two hi.one (by omega) hw4 hi.memory hi.scratch (by omega)
    have he := full_add_result xs ys small (by dsimp [small]; omega) (by dsimp [small]; omega)
    change arithResult false xs ys small = _ at he
    rw [he] at hlen hdigits
    have hl : (bitsToNat xs + bitsToNat ys).bits.length ≤ small := by
      rw [← he]; exact arithResult_length _ _ _ _
    exact ⟨steps, out, frontier, htime_small ht,
      tr.weaken ((arithFrame_length_mono (hsmall.trans hnA)).trans Finset.subset_union_left),
      hout, hlen, hdigits, by rw [hf]; omega, by rw [hf]; omega, by rw [hf]; omega, hl.trans hsmall⟩
  | sub =>
    dsimp only [Operation.eval]
    obtain ⟨steps, out, ht, tr, hout, hlen, hf, hdigits⟩ :=
      addSub_trace w p q capacity vp vq frontier true C hc xs ys m hp hn hd hqp hqn hqd hx hy
        hi.frontier_value hi.two hi.one (by omega) hw4 hi.memory hi.scratch (by omega)
    have he := full_sub_result xs ys small (by dsimp [small]; omega) (by dsimp [small]; omega)
    change arithResult true xs ys small = _ at he
    rw [he] at hlen hdigits
    have hl : (bitsToNat xs - bitsToNat ys).bits.length ≤ small := by
      rw [← he]; exact arithResult_length _ _ _ _
    exact ⟨steps, out, frontier, htime_small ht,
      tr.weaken ((arithFrame_length_mono (hsmall.trans hnA)).trans Finset.subset_union_left),
      hout, hlen, hdigits, by rw [hf]; omega, by rw [hf]; omega, by rw [hf]; omega, hl.trans hsmall⟩
  | mul =>
    dsimp only [Operation.eval]
    obtain ⟨steps, out, ht, tr, hout, hlen, hf, hdigits, hl⟩ :=
      product_trace w p q capacity vp vq frontier C hc xs ys m hp hn hd hqp hqn hqd hx hy
        hi.frontier_value hi.two hi.one (by omega) hw4 hi.memory hi.scratch (by omega)
    have hpow : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by (dsimp [n]; omega)) (by omega)
    refine ⟨steps, out, frontier, ?_,
      tr.weaken ((arithFrame_length_mono hnA).trans Finset.subset_union_left),
      hout, hlen, hdigits, by rw [hf]; omega, by rw [hf]; omega, by rw [hf]; omega, hl⟩
    change steps ≤ 128 * n ^ 2 + 128 at ht
    dsimp [work]
    omega
  | div =>
      dsimp only [Operation.eval]
      obtain ⟨steps, out, result, ht, tr, hout, hlen, hlo, hhi, hdigits, hspan, _, hl⟩ :=
        (division_arithmetic_trace false) w p q capacity vp vq frontier (m (ar 131)) C hc xs ys m
          hi.canonical_left hi.canonical_right hp hn hd hqp hqn hqd hx hy hi.frontier_value rfl
          hi.two hi.one hbound hw4 hi.memory hi.scratch hi.arena
      simp only [Bool.false_eq_true, ↓reduceIte,
        FasterSVP.GDD26.WordRAM.LibWordSize.Sim.Arithmetic.eval,
        divModDigits_canonical] at hlen hdigits hspan hl
      change steps ≤ 256 * n ^ 3 + 256 at ht
      exact ⟨steps, out, result, by dsimp [work] at *; omega, tr, hout, hlen, hdigits, hspan, hlo, hhi, hl⟩
  | mod =>
      dsimp only [Operation.eval]
      obtain ⟨steps, out, result, ht, tr, hout, hlen, hlo, hhi, hdigits, hspan, _, hl⟩ :=
        (division_arithmetic_trace true) w p q capacity vp vq frontier (m (ar 131)) C hc xs ys m
          hi.canonical_left hi.canonical_right hp hn hd hqp hqn hqd hx hy hi.frontier_value rfl
          hi.two hi.one hbound hw4 hi.memory hi.scratch hi.arena
      simp only [↓reduceIte, FasterSVP.GDD26.WordRAM.LibWordSize.Sim.Arithmetic.eval,
        divModDigits_canonical] at hlen hdigits hspan hl
      change steps ≤ 256 * n ^ 3 + 256 at ht
      exact ⟨steps, out, result, by dsimp [work] at *; omega, tr, hout, hlen, hdigits, hspan, hlo, hhi, hl⟩

end LinftySVP.WordRAM.Multiword
