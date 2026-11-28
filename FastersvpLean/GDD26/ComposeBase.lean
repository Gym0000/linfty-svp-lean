import FastersvpLean.GDD26.WordRAMLemmas

/-!
# GDD26: deterministic semantics and memory relocation for oracle substitution

## Modelling notes

This module uses the unchanged word-RAM model and the corrected `ComposeStatement`.
Its operational facts follow Appendix C.1.1; that appendix has no numbered lemmas
for deterministic iteration, relocation, or memory copying. Lemma C.2 concerns a
more general probabilistic bounded simulation, so it is not asserted verbatim here.
-/

/-!
## Deterministic semantics

### Modelling notes

The computational model and resource accounting are exactly those of `WordRAM.lean`.
For a deterministic program the PMF semantics is the pure distribution at the iterated
state transformer below. The transformer is total on all programs, with an arbitrary
zero-bit choice for `randBit`; its identification with the PMF semantics always assumes
`Program.Deterministic`. Appendix C.1.1 gives the computational model, rather than numbered
lemmas for these operational facts; the docstrings quote that appendix without inventing
paper lemma numbers.
-/

noncomputable section

namespace FasterSVP.GDD26.WordRAM.Compose

/-- The state transformer of a deterministic oracle program. On `randBit` it chooses zero;
that branch is excluded whenever its agreement with `stepO` is used. -/
def stepFn (w : ℕ) (O : Oracle) (P : Program) (s : State) : State :=
  if s.halted then s else
  match P[s.pc]? with
  | none => { s with halted := true }
  | some .halt => s.advance w s.pc s.mem true
  | some (.randBit d) => s.advance w (s.pc + 1) (s.mem.update d 0) false
  | some (.oracle a) =>
      let p := s.mem a
      let q := readBitsAt s.mem p
      let ans := O q
      let m := writeBitsAt s.mem p ans
      { s.advance w (s.pc + 1) m false with time := s.time + 1 + q.length + ans.length }
  | some i =>
      let r := i.exec w s.pc s.mem
      s.advance w r.1 r.2 false

/-- Appendix C.1.1: "A randomized word RAM uses independent uniform bits and word size
w = Θ(n + log(B + f + 2)), with a constant large enough for all addresses."
Removing the random-bit instruction makes one step exactly the pure state transformer. -/
theorem stepO_eq_pure_stepFn (w : ℕ) (O : Oracle) (P : Program)
    (hP : P.Deterministic) (s : State) :
    stepO w O P s = PMF.pure (stepFn w O P s) := by
  cases hh : s.halted with
  | true => simp [stepO, stepFn, hh]
  | false =>
    cases hi : P[s.pc]? with
    | none => simp [stepO, stepFn, hh, hi]
    | some i =>
      cases i <;> first
        | exact False.elim (hP _ (List.mem_of_getElem? hi) _ rfl)
        | simp [stepO, stepFn, hh, hi]

/-- Appendix C.1.1: "Bounds hold on every execution."
Halted states are fixed points of the deterministic transformer. -/
theorem stepFn_halted (w : ℕ) (O : Oracle) (P : Program) (s : State)
    (hs : s.halted = true) : stepFn w O P s = s := by
  simp [stepFn, hs]

/-- Appendix C.1.1: "Bounds hold on every execution."
Iterating from a halted state leaves the complete state unchanged. -/
theorem iterate_halted (w : ℕ) (O : Oracle) (P : Program) (k : ℕ) (s : State)
    (hs : s.halted = true) : (stepFn w O P)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, stepFn_halted w O P s hs, ih]

end FasterSVP.GDD26.WordRAM.Compose

/-!
## Interleaved-memory relocation

### Modelling notes

The memory and instruction semantics are those of `WordRAM.lean`, unchanged.  Logical
address `a` in lane `r` has physical address `3 * a + r`; lanes 0, 1 and 2 serve the
caller, subroutine and scratch space, respectively.  No address is reduced modulo the
word modulus: only stored values are words in this model.  These are operational
consequences of Appendix C.1.1, which has no numbered relocation lemma.  The quoted
paper statements below identify the model rather than attribute new numbered results
to the paper.  Oracle instructions are only relocated syntactically here; their
`stepO` effect requires the separate query/answer copying simulation.
-/

namespace FasterSVP.GDD26.WordRAM.Compose

/-- Physical address of a cell in an interleaved memory lane. -/
def laneAddr (r a : ℕ) : ℕ := 3 * a + r

/-- A physical memory agrees with a logical memory throughout lane `r`. -/
def LaneRel (r : ℕ) (m M : ℕ →₀ ℕ) : Prop := ∀ a, M (laneAddr r a) = m a

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
descriptions, output, and temporary storage."
Different logical cells occupy different physical cells. -/
theorem laneAddr_injective (r : ℕ) : Function.Injective (laneAddr r) := by
  intro a b h
  dsimp [laneAddr] at h
  omega

end FasterSVP.GDD26.WordRAM.Compose

/-!
## Bit-string memory and cleanup

### Modelling notes

The functional memory operations, natural-valued cells, and normalization of nonzero words
to Boolean `true` are exactly those of `WordRAM.lean`. These lemmas describe the memory
effects required by copying and cleanup; they do not assert that these operations execute in
one machine instruction. Appendix C.1.1 gives the computational model without numbered
lemmas for these operational facts, so the docstrings quote that appendix without inventing
lemma numbers.
-/

namespace FasterSVP.GDD26.WordRAM.Compose

/-- Appendix C.1.1: "Space counts bits, including vectors, IDs, seeds, indices, code
descriptions, output, and temporary storage."
An address-range bound is equivalent to a bound on every nonzero cell. -/
theorem usedCells_le_iff (m : ℕ →₀ ℕ) (n : ℕ) :
    usedCells m ≤ n ↔ ∀ a, m a ≠ 0 → a < n := by
  simp only [usedCells, Finset.sup_le_iff, Finsupp.mem_support_iff]
  constructor
  · intro h a ha
    have := h a ha
    omega
  · intro h a ha
    have := h a ha
    omega

end FasterSVP.GDD26.WordRAM.Compose
