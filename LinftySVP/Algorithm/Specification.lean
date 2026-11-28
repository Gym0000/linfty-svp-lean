import LinftySVP.Algorithm.Model
import LinftySVP.Basic
import FastersvpLean.GDD26.EncodingLemmas

/-!
# Public execution and output contracts for infinity-SVP

This module specifies, but does not construct, the final algorithm. A single
deep-embedded program must work for every positive-dimensional nonsingular
rational basis. The mathematical decoder is only an interpretation of an
explicitly stored bit string, never a primitive that computes a lattice vector.

The buffer ABI uses cell 0 for length and cells 1 through length for tagged
bits: 1 means false and 2 means true. In particular, false bits are not absent
sparse cells. Malformed buffers do not constitute outputs. All retained data,
including output buffers, must remain in machine memory until actually erased.
-/

noncomputable section

namespace LinftySVP.Algorithm

open scoped BigOperators

/-- The frozen binary basis encoding; its length is the input-size parameter. -/
abbrev encodeBasis {n : ℕ} (B : RationalBasis n) : List Bool :=
  FasterSVP.GDD26.encBasis B

abbrev inputSize {n : ℕ} (B : RationalBasis n) : ℕ :=
  FasterSVP.GDD26.size B

/-- Initial memory: a length header followed by nonzero tagged bit cells. -/
def loadBits (x : List Bool) : Memory :=
  Finsupp.single 0 (x.length : ℤ) +
    ∑ i : Fin x.length,
      Finsupp.single (1 + (i : ℕ)) (if x[i] then (2 : ℤ) else 1)

/-- A valid buffer stores every bit, including false, in a nonzero cell. -/
def WellFormedBuffer (m : Memory) : Prop :=
  0 ≤ m 0 ∧ ∀ i : Fin (m 0).toNat, m (1 + (i : ℕ)) = 1 ∨ m (1 + (i : ℕ)) = 2

/-- Semantic observation of the declared buffer, not a free machine instruction. -/
def readBits (m : Memory) : List Bool :=
  List.ofFn fun i : Fin (m 0).toNat => decide (m (1 + (i : ℕ)) = 2)

@[simp] theorem loadBits_header (x : List Bool) : loadBits x 0 = x.length := by
  simp [loadBits]

@[simp] theorem loadBits_bit (x : List Bool) (i : Fin x.length) :
    loadBits x (1 + (i : ℕ)) = if x[i] then (2 : ℤ) else 1 := by
  classical
  simp only [loadBits, Finsupp.add_apply, Finset.sum_apply']
  rw [Finsupp.single_eq_of_ne (by omega : 1 + (i : ℕ) ≠ 0), zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    apply Finsupp.single_eq_of_ne
    intro h
    apply hji
    apply Fin.ext
    omega
  · simp

theorem loadBits_wellFormed (x : List Bool) : WellFormedBuffer (loadBits x) := by
  constructor
  · simp
  · intro i
    have hi : (i : ℕ) < x.length := by simpa using i.isLt
    have h := loadBits_bit x ⟨i, hi⟩
    change loadBits x (1 + (i : ℕ)) = 1 ∨ loadBits x (1 + (i : ℕ)) = 2
    rw [h]
    split <;> simp

@[simp] theorem readBits_loadBits (x : List Bool) : readBits (loadBits x) = x := by
  apply List.ext_getElem
  · simp [readBits]
  · intro i hi hj
    have hix : i < x.length := by simpa [readBits] using hi
    simp only [readBits, List.getElem_ofFn]
    have h := loadBits_bit x ⟨i, hix⟩
    change decide (loadBits x (1 + i) = 2) = x[i]
    rw [h]
    cases x[i] <;> decide

/-- The output cannot hide an arbitrarily long string of zero bits in default
sparse cells: every declared bit occupies a distinct nonzero memory cell. -/
theorem buffer_length_le_space {m : Memory} (h : WellFormedBuffer m) :
    (m 0).toNat ≤ FasterSVP.RAM.space m := by
  classical
  let f : Fin (m 0).toNat → m.support := fun i =>
    ⟨1 + (i : ℕ), Finsupp.mem_support_iff.mpr (by
      rcases h.2 i with hi | hi <;> rw [hi] <;> norm_num)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have := congrArg Subtype.val hij
    change 1 + (i : ℕ) = 1 + (j : ℕ) at this
    omega
  have hc : (m 0).toNat ≤ m.support.card := by
    simpa using Fintype.card_le_of_injective f hf
  apply hc.trans
  change m.support.card ≤ m.support.sum (fun a =>
    FasterSVP.RAM.bitsN a + FasterSVP.RAM.bits (m a) + 1)
  calc
    m.support.card = ∑ _a ∈ m.support, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega

open Classical in
/-- A decoder may inspect only the stored output buffer. -/
def decodeOutput (n : ℕ) (m : Memory) : Option (Fin n → ℚ) :=
  if WellFormedBuffer m then FasterSVP.GDD26.decodeVec n (readBits m) else none

@[simp] theorem decodeOutput_loadBits {n : ℕ} (v : Fin n → ℚ) :
    decodeOutput n (loadBits (FasterSVP.GDD26.encVec v)) = some v := by
  simp [decodeOutput, loadBits_wellFormed, FasterSVP.GDD26.decodeVec_encVec]

/-- The input domain of the final theorem; no zero-dimensional convention is hidden. -/
def ValidInput {n : ℕ} (B : RationalBasis n) : Prop := 1 ≤ n ∧ B.det ≠ 0

def LegalOutput {n : ℕ} (B : RationalBasis n) (m : Memory) : Prop :=
  ∃ v, decodeOutput n m = some v ∧ v ∈ lattice B ∧ v ≠ 0

def GoodOutput {n : ℕ} (B : RationalBasis n) (m : Memory) : Prop :=
  ∃ v, decodeOutput n m = some v ∧ IsShortestInfinity B v

theorem GoodOutput.legal {n : ℕ} {B : RationalBasis n} {m : Memory}
    (h : GoodOutput B m) : LegalOutput B m := by
  obtain ⟨v, hd, hv, hv0, _⟩ := h
  exact ⟨v, hd, hv, hv0⟩

/-- The resource-bounded observation of the actual instruction semantics. -/
def execute (P : Program) (x : List Bool) (fuel : ℕ) : PMF State :=
  FasterSVP.RAM.run P fuel (FasterSVP.RAM.init (loadBits x))

/-- All finite executions, not just a high-probability good event, must obey this.
Fuel is a logical observation bound; reaching fuel without halting is not success. -/
def EveryExecution (P : Program) (x : List Bool) (fuel T S : ℕ)
    (Ok : Memory → Prop) : Prop :=
  ∀ s ∈ (execute P x fuel).support,
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ S ∧ Ok s.mem

/-- The support formulation also applies to every concrete finite path. -/
theorem EveryExecution.on_execution {P : Program} {x : List Bool} {fuel T S : ℕ}
    {Ok : Memory → Prop} (h : EveryExecution P x fuel T S Ok) {s : State}
    (path : Execution P fuel (init (loadBits x)) s) :
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ S ∧ Ok s.mem :=
  h s ((mem_support_run_iff_execution P fuel _ _).mpr path)

/-- A nonhalting prefix and a malformed result are both explicit `none` outcomes. -/
def observedOutput (n : ℕ) (s : State) : Option (Fin n → ℚ) :=
  if s.halted then decodeOutput n s.mem else none

def decodedOutputLaw (n : ℕ) (P : Program) (x : List Bool) (fuel : ℕ) :
    PMF (Option (Fin n → ℚ)) :=
  (execute P x fuel).map (observedOutput n)

/-- Success is measured on the very same execution distribution as the costs. -/
def successProb {n : ℕ} (B : RationalBasis n) (P : Program)
    (x : List Bool) (fuel : ℕ) : ENNReal :=
  (decodedOutputLaw n P x fuel).toOuterMeasure
    {o | ∃ v, o = some v ∧ IsShortestInfinity B v}

theorem successProb_eq_execution {n : ℕ} (B : RationalBasis n)
    (P : Program) (x : List Bool) (fuel : ℕ) :
    successProb B P x fuel = (execute P x fuel).toOuterMeasure
      {s | s.halted = true ∧ GoodOutput B s.mem} := by
  rw [successProb, decodedOutputLaw, PMF.toOuterMeasure_map_apply]
  congr 1
  ext s
  cases hs : s.halted <;> simp [observedOutput, hs, GoodOutput]

/-- Exact distributional refinement to an ideal experiment. It is a proof
obligation about an actual program, not an extra random instruction. -/
def RealizesLaw {n : ℕ} (P : Program) (x : List Bool) (fuel : ℕ)
    (reference : PMF (Fin n → ℚ)) : Prop :=
  decodedOutputLaw n P x fuel = reference.map some

/-- Standard-library calls must be actual programs with these proofs.
Input-dependent functions below are logical bounds, not executable primitives.
Linking, frame preservation and any high-level-to-RAM refinement remain explicit. -/
structure SubroutineCertificate (domain : List Bool → Prop)
    (relation : List Bool → Memory → Prop) where
  program : Program
  fuel : List Bool → ℕ
  timeBound : List Bool → ℕ
  spaceBound : List Bool → ℕ
  correct : ∀ x, domain x → EveryExecution program x (fuel x)
    (timeBound x) (spaceBound x) (relation x)

/-- One common envelope for time and space, with uniform coefficient and degree. -/
def exponentialPolyBound (C k n inputLength : ℕ) : ℕ :=
  C * 3 ^ n * (n + inputLength + 1) ^ k

/-- Frozen target of Theorem 1.1 in the log-cost sparse RAM model.

`P`, `C`, and `k` are chosen before the dimension or basis. All executions must
halt, have legal outputs and meet both resource bounds; only exact optimality
has a probabilistic guarantee. This file only states the specification, and
`theorem_1_1` in `Layered/Assembly/FinalMain.lean` proves it for a concrete program.
-/
def InfinitySVPSpec (P : Program) : Prop :=
  ∃ C k : ℕ, 1 ≤ C ∧ ∀ (n : ℕ) (B : RationalBasis n), ValidInput B →
    let bound := exponentialPolyBound C k n (inputSize B)
    EveryExecution P (encodeBasis B) bound bound bound (LegalOutput B) ∧
      (2 / 3 : ENNReal) ≤ successProb B P (encodeBasis B) bound

end LinftySVP.Algorithm
