import LinftySVP.Layered.Enumeration.Proofs.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Public list output for enumeration of all infinity-shortest vectors -/

namespace LinftySVP.Layered.Enumeration

open Algorithm
open FasterSVP.GDD26 (encNat encVec decNat decRats decNat_encNat decRats_encVec)

variable {n : ℕ}

/-- Dimension, number of vectors, then their coordinates in list order. -/
def encodeVectorList (vs : List (Vec n)) : List Bool :=
  encNat n ++ encNat vs.length ++ (vs.map encVec).flatten

private def readVectors (n : ℕ) : ℕ → List Bool → Option (List (Vec n))
  | 0, bs => if bs.isEmpty then some [] else none
  | count + 1, bs => do
    let (qs, rest) ← decRats n bs
    if h : qs.length = n then
      let tail ← readVectors n count rest
      return (fun i : Fin n => qs[i.val]) :: tail
    else none

private theorem readVectors_payload (vs : List (Vec n)) :
    readVectors n vs.length (vs.map encVec).flatten = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [readVectors, decRats_encVec, ih]

private def parseVectorList (n : ℕ) (bs : List Bool) : Option (List (Vec n)) := do
  let (dim, rest) ← decNat bs
  if dim = n then
    let (count, body) ← decNat rest
    readVectors n count body
  else none

/-- The last vector must consume the whole payload. Comparing the parsed list's
canonical encoding also checks the headers and the rational representations. -/
def decodeVectorList (n : ℕ) (bs : List Bool) : Option (List (Vec n)) :=
  (parseVectorList n bs).filter fun vs => encodeVectorList vs == bs

@[simp] theorem decodeVectorList_encodeVectorList (vs : List (Vec n)) :
    decodeVectorList n (encodeVectorList vs) = some vs := by
  simp [decodeVectorList, parseVectorList, encodeVectorList, List.append_assoc,
    decNat_encNat, readVectors_payload]

theorem decodeVectorList_eq_some_iff {bs : List Bool} {vs : List (Vec n)} :
    decodeVectorList n bs = some vs ↔ bs = encodeVectorList vs := by
  constructor
  · intro h
    exact (eq_of_beq (Option.filter_eq_some_iff.mp h).2).symm
  · rintro rfl
    exact decodeVectorList_encodeVectorList vs

theorem decodeVectorList_unique {bs : List Bool} {vs ws : List (Vec n)}
    (hv : decodeVectorList n bs = some vs) (hw : decodeVectorList n bs = some ws) :
    vs = ws := Option.some.inj (hv.symm.trans hw)

theorem encodeVectorList_injective (n : ℕ) : Function.Injective (@encodeVectorList n) :=
  fun vs ws h => decodeVectorList_unique (decodeVectorList_encodeVectorList vs)
    ((decodeVectorList_eq_some_iff (vs := ws)).mpr h)

noncomputable section

open Classical in
def decodeAllOutput (n : ℕ) (m : Memory) : Option (List (Vec n)) :=
  if WellFormedBuffer m then decodeVectorList n (readBits m) else none

@[simp] theorem decodeAllOutput_loadBits (vs : List (Vec n)) :
    decodeAllOutput n (loadBits (encodeVectorList vs)) = some vs := by
  simp [decodeAllOutput, loadBits_wellFormed]

/-- This contract applies to every execution, including a cutoff or an interrupted round. -/
def LegalAllOutput (B : RationalBasis n) (m : Memory) : Prop :=
  ∃ vs, decodeAllOutput n m = some vs ∧ vs.Nodup ∧ vs ≠ [] ∧
    ∀ v ∈ vs, v ∈ lattice B ∧ v ≠ 0

/-- Membership tests the vector with its sign, and each vector appears exactly once. -/
def AllShortestList (B : RationalBasis n) (vs : List (Vec n)) : Prop :=
  vs.Nodup ∧ vs ≠ [] ∧ ∀ v, v ∈ vs ↔ IsShortestInfinity B v

def GoodAllOutput (B : RationalBasis n) (m : Memory) : Prop :=
  ∃ vs, decodeAllOutput n m = some vs ∧ AllShortestList B vs

theorem GoodAllOutput.legal {B : RationalBasis n} {m : Memory}
    (h : GoodAllOutput B m) : LegalAllOutput B m := by
  obtain ⟨vs, hd, hnd, hne, hall⟩ := h
  refine ⟨vs, hd, hnd, hne, fun v hv => ?_⟩
  exact ⟨((hall v).mp hv).1, ((hall v).mp hv).2.1⟩

theorem AllShortestList.both_signs {B : RationalBasis n} {vs : List (Vec n)}
    (h : AllShortestList B vs) {v : Vec n} (hv : IsShortestInfinity B v) :
    v ∈ vs ∧ -v ∈ vs := by
  refine ⟨(h.2.2 v).mpr hv, (h.2.2 (-v)).mpr ?_⟩
  exact ⟨neg_mem_lattice hv.1, neg_ne_zero.mpr hv.2.1, by
    simpa only [infNorm_neg] using hv.2.2⟩

def observedAllOutput (n : ℕ) (s : State) : Option (List (Vec n)) :=
  if s.halted then decodeAllOutput n s.mem else none

def decodedAllOutputLaw (n : ℕ) (P : Program) (x : List Bool) (fuel : ℕ) :
    PMF (Option (List (Vec n))) :=
  (execute P x fuel).map (observedAllOutput n)

def allSuccessProb (B : RationalBasis n) (P : Program) (x : List Bool) (fuel : ℕ) : ENNReal :=
  (decodedAllOutputLaw n P x fuel).toOuterMeasure
    {o | ∃ vs, o = some vs ∧ AllShortestList B vs}

theorem allSuccessProb_eq_execution (B : RationalBasis n) (P : Program) (x : List Bool)
    (fuel : ℕ) : allSuccessProb B P x fuel = (execute P x fuel).toOuterMeasure
      {s | s.halted = true ∧ GoodAllOutput B s.mem} := by
  rw [allSuccessProb, decodedAllOutputLaw, PMF.toOuterMeasure_map_apply]
  congr 1
  ext s
  cases hs : s.halted <;> simp [observedAllOutput, hs, GoodAllOutput]

def AllShortestSpec (P : Program) : Prop :=
  ∃ C k : ℕ, 1 ≤ C ∧ ∀ (n : ℕ) (B : RationalBasis n), ValidInput B →
    let bound := exponentialPolyBound C k n (inputSize B)
    EveryExecution P (encodeBasis B) bound bound bound (LegalAllOutput B) ∧
      (2 / 3 : ENNReal) ≤ allSuccessProb B P (encodeBasis B) bound


end
end LinftySVP.Layered.Enumeration
