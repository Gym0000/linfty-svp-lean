import LinftySVP.Algorithm.Specification
import LinftySVP.Layered.Enumeration.Specification
import FastersvpLean.GDD26.WordRAM

/-! # Word-RAM statements of the two main theorems

The paper, §1.1 "Formal verification": the verified log-cost programs, compiled to a
randomized word RAM with `w = Θ(n + log bits(B))`-bit words, keep their output
distributions and their `Õ(3ⁿ)` time and space bounds. `InfinitySVPSpec` and
`AllShortestSpec` state the two theorems directly on the word RAM; the relational
`CompiledOutputLawSpec` states that compilation preserves the output law.

* Machine: `FasterSVP.GDD26.WordRAM`. Instructions cost one step, programs may draw
  random bits, and oracle instructions are excluded (`Program.OracleFree`). Space is
  dense and in bits: `peak` is the maximum over the run of `w · usedCells`.
* Word size: `wordSize c n S = c · (n + Nat.size S + 1)`, with `S` the binary input
  length. The constant `c` is chosen together with `C` and `k`, after the program and
  before the input.
* Input and output are bit strings (`loadInput`, `readOutput`). Legality and success
  use exactly the decoders of the log-cost specifications: `decodeVec` for
  Theorem 1.1 and `decodeVectorList` for Theorem 1.2.
* Every execution halts within `C·3ⁿ·(n+S+1)^k` word instructions and bits, as in the
  log-cost specifications; only optimality is probabilistic. -/

noncomputable section
namespace LinftySVP.Layered.WordRAMSpec

open LinftySVP.Algorithm
open FasterSVP.GDD26.WordRAM (exec readOutput)

/-- A word-RAM program (named to avoid the log-cost `Algorithm.Program`). -/
abbrev WProgram := FasterSVP.GDD26.WordRAM.Program

/-- The word size `Θ(n + log bits(B))`; `c` is part of the constructed algorithm. -/
def wordSize (c n S : ℕ) : ℕ := c * (n + Nat.size S + 1)

/-- Every finite execution halts within `T` word instructions, its peak dense space is
at most `S` bits, and its output bit string satisfies `Ok`. Fuel only bounds the
observation; reaching it without halting is a violation. -/
def EveryExecution (w : ℕ) (Q : WProgram) (x : List Bool) (fuel T S : ℕ)
    (Ok : List Bool → Prop) : Prop :=
  ∀ t ∈ (exec w Q x fuel).support,
    t.halted = true ∧ t.time ≤ T ∧ t.peak ≤ S ∧ Ok (readOutput t.mem)

/-- On the same execution law: probability that the run halted with an output in `Good`. -/
def outputProb (w : ℕ) (Q : WProgram) (x : List Bool) (fuel : ℕ)
    (Good : List Bool → Prop) : ENNReal :=
  (exec w Q x fuel).toOuterMeasure {t | t.halted = true ∧ Good (readOutput t.mem)}

/-! ## Theorem 1.1: one shortest vector -/

def LegalVector {n : ℕ} (B : RationalBasis n) (out : List Bool) : Prop :=
  ∃ v, FasterSVP.GDD26.decodeVec n out = some v ∧ v ∈ lattice B ∧ v ≠ 0

def ShortestVector {n : ℕ} (B : RationalBasis n) (out : List Bool) : Prop :=
  ∃ v, FasterSVP.GDD26.decodeVec n out = some v ∧ IsShortestInfinity B v

/-- Theorem 1.1 on the word RAM: success probability at least `2/3`. -/
def InfinitySVPSpec (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ C k c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
    ∀ (n : ℕ) (B : RationalBasis n), ValidInput B →
      let w := wordSize c n (inputSize B)
      let bound := exponentialPolyBound C k n (inputSize B)
      EveryExecution w Q (encodeBasis B) bound bound bound (LegalVector B) ∧
        (2 / 3 : ENNReal) ≤ outputProb w Q (encodeBasis B) bound (ShortestVector B)

/-! ## Theorem 1.2: all shortest vectors -/

def LegalList {n : ℕ} (B : RationalBasis n) (out : List Bool) : Prop :=
  ∃ vs, Enumeration.decodeVectorList n out = some vs ∧ vs.Nodup ∧ vs ≠ [] ∧
    ∀ v ∈ vs, v ∈ lattice B ∧ v ≠ 0

def AllShortest {n : ℕ} (B : RationalBasis n) (out : List Bool) : Prop :=
  ∃ vs, Enumeration.decodeVectorList n out = some vs ∧ Enumeration.AllShortestList B vs

/-- Theorem 1.2 on the word RAM: success probability at least `2/3`. -/
def AllShortestSpec (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ C k c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
    ∀ (n : ℕ) (B : RationalBasis n), ValidInput B →
      let w := wordSize c n (inputSize B)
      let bound := exponentialPolyBound C k n (inputSize B)
      EveryExecution w Q (encodeBasis B) bound bound bound (LegalList B) ∧
        (2 / 3 : ENNReal) ≤ outputProb w Q (encodeBasis B) bound (AllShortest B)

/-- The paper's “Formal verification” paragraph. Instantiate `Q` with `Compiler.ABI.program P`
for each concrete source program. Both machines have finished at the horizons used
for the equality of bit-string laws. The target resources use that very word size
and horizon. Source and target envelopes can have different constants and degrees. -/
def CompiledOutputLawSpec (P : Algorithm.Program) (Q : WProgram) : Prop :=
  Q.OracleFree ∧ ∃ Cs ks C k c : ℕ, 1 ≤ Cs ∧ 1 ≤ C ∧ 1 ≤ c ∧
    ∀ (n : ℕ) (B : RationalBasis n), ValidInput B →
      let x := encodeBasis B
      let steps := exponentialPolyBound Cs ks n (inputSize B)
      let bound := exponentialPolyBound C k n (inputSize B)
      let w := wordSize c n (inputSize B)
      Algorithm.EveryExecution P x steps steps steps WellFormedBuffer ∧
        EveryExecution w Q x bound bound bound (fun _ => True) ∧
        (exec w Q x bound).map (fun t => readOutput t.mem) =
          (execute P x steps).map (fun t => readBits t.mem)

end LinftySVP.Layered.WordRAMSpec
