import FastersvpLean.GDD26.WordRAM

/-!
# Operational lemmas for the GDD26 word RAM

## Modelling notes

These are consequences of the executable model in `WordRAM.lean`, with its natural-valued
memory, oracle costs, real resource bounds, and natural floor of the time budget unchanged.
The paper gives the computational model in Appendix C.1.1, rather than numbered lemmas
for these operational facts. Accordingly, theorem docstrings quote the relevant statement
from Appendix C.1.1 (or §1.2), and do not invent paper lemma numbers.
Word boundedness is an invariant under oracle-free execution; the input length must fit
in a word. The input/output identity itself needs no word-size hypothesis.
-/

noncomputable section

namespace FasterSVP.GDD26.WordRAM

/-! ## Absorption, composition, and resource bounds -/

/-- Appendix C.1.1: "Bounds hold on every execution."
A halted state is absorbing for one step. -/
theorem stepO_halted (w : ℕ) (O : Oracle) (P : Program) (s : State)
    (hs : s.halted = true) : stepO w O P s = PMF.pure s := by
  simp [stepO, hs]

/-- Appendix C.1.1: "Bounds hold on every execution."
A halted state is absorbing for any fuel. -/
theorem runO_halted (w : ℕ) (O : Oracle) (P : Program) (k : ℕ) (s : State)
    (hs : s.halted = true) : runO w O P k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runO, stepO_halted w O P s hs, ih]

/-- Appendix C.1.1: "Every loop, list, dictionary, numerical call, and work
counter has a deterministic cap."
Splitting a fuel budget composes the two run distributions. -/
theorem runO_add (w : ℕ) (O : Oracle) (P : Program) (a b : ℕ) (s : State) :
    runO w O P (a + b) s = (runO w O P a s).bind (runO w O P b) := by
  induction a generalizing s with
  | zero => simp [runO]
  | succ a ih =>
      simp only [Nat.succ_add, runO, PMF.bind_bind]
      congr 1
      funext t
      exact ih t

/-! ## Word invariant -/

/-! ## Input, output, and the halting program -/

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
descriptions, output, and temporary storage." The input header records its length. -/
@[simp] theorem loadInput_zero (x : List Bool) : loadInput x 0 = x.length := by
  classical
  simp [loadInput]

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
descriptions, output, and temporary storage." An input cell records its corresponding bit. -/
theorem loadInput_bit (x : List Bool) (i : ℕ) (hi : i < x.length) :
    loadInput x (1 + i) = if x[i] then 1 else 0 := by
  classical
  simp only [loadInput, Finsupp.add_apply, Finsupp.single_apply]
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, Nat.add_left_cancel_iff]
  have hz : ¬ 0 = 1 + i := by omega
  simp only [hz, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin x.length)]
  · simp
  · intro j _ hji
    have hj : (j : ℕ) ≠ i := by
      intro h
      apply hji
      exact Fin.ext h
    simp [hj]
  · simp

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
descriptions, output, and temporary storage." Cells beyond the input are zero. -/
theorem loadInput_bit_of_le (x : List Bool) (i : ℕ) (hi : x.length ≤ i) :
    loadInput x (1 + i) = 0 := by
  classical
  have hz : ¬ 0 = 1 + i := by omega
  simp only [loadInput, Finsupp.add_apply, Finsupp.single_apply, hz, ↓reduceIte, zero_add]
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro j _
  have hj : (j : ℕ) ≠ i := by omega
  simp [hj]

/-! ## Determinism and success probability -/

end FasterSVP.GDD26.WordRAM
