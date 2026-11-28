import LinftySVP.Algorithm.Model

/-!
# Uniform logarithmic price and dense memory accesses
Every charged address includes its instruction operands and any jump target.
Load and store additionally expose the effective data address. Constants pay for their literal.
-/

namespace LinftySVP.Layered
open Algorithm

def price (A W : ℕ) := 1 + 3*A + (W+1)^2

def memoryAddresses (m : Memory) : Instr → List ℕ
  | .const d _ | .randBit d | .jmpPos d _ => [d]
  | .add d a b | .sub d a b | .mul d a b | .ediv d a b | .emod d a b => [d,a,b]
  | .load d p => [d,p,(m p).toNat]
  | .store p s => [p,s,(m p).toNat]
  | .halt => []

def pricedAddresses (m : Memory) (i : Instr) : List ℕ :=
  match i with
  | .jmpPos a t => [a,t]
  | op => memoryAddresses m op

def operands (m : Memory) : Instr → List ℤ
  | .const _ z => [z]
  | .add _ a b | .sub _ a b | .mul _ a b | .ediv _ a b | .emod _ a b => [m a, m b]
  | .load _ p => [m p, m (m p).toNat]
  | .store p s => [m p, m s]
  | .jmpPos a _ => [m a]
  | .randBit _ | .halt => []

def FitsPrice (A W : ℕ) (m : Memory) (i : Instr) : Prop :=
  (∀ a ∈ pricedAddresses m i, a < 2^A) ∧ ∀ z ∈ operands m i, bits z ≤ W

theorem cost_le_price {A W : ℕ} {m : Memory} {i : Instr} (h : FitsPrice A W m i) :
    instructionCost m i ≤ price A W := by
  obtain ⟨addr, val⟩ := h
  have widths : ∀ a ∈ pricedAddresses m i, addressBits a ≤ A :=
    fun a ha => Nat.size_le.mpr (addr a ha)
  have linear : 2*W ≤ (W+1)*(W+1) := by nlinarith [Nat.zero_le (W*W)]
  cases i <;> simp [pricedAddresses, memoryAddresses, operands, addressBits, bits] at widths val <;>
    simp only [instructionCost, FasterSVP.RAM.Instr.cost, price, pow_two]
  all_goals first | omega | (
    have prod := Nat.mul_le_mul (Nat.add_le_add_right val.1 1) (Nat.add_le_add_right val.2 1)
    omega)

def AtSteps (P : Program) (k : ℕ) (s : State) (ok : Memory → Instr → Prop) : Prop :=
  ∀ j < k, ∀ u ∈ (run P j s).support, u.halted = false →
    ∀ i, P[u.pc]? = some i → ok u.mem i

def Dense (m : Memory) (hi : ℕ) : Prop := ∀ a ∈ m.support, a < hi

theorem dense_iff_tail {m : Memory} {hi : ℕ} :
    Dense m hi ↔ ∀ a, hi ≤ a → m a = 0 := by
  constructor
  · intro hd a ha
    by_contra hn
    exact (Nat.not_lt_of_ge ha) (hd a (Finsupp.mem_support_iff.mpr hn))
  · intro ht a ha
    exact Nat.lt_of_not_ge fun hn => (Finsupp.mem_support_iff.mp ha) (ht a hn)

end LinftySVP.Layered
