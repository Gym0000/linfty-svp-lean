import LinftySVP.Layered.Impl.Gamma.Row

/-! Bounds for the actual operands of a rational row scan. The raw
denominator is a product of the denominators read so far. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Row

open Algorithm

structure InputBounds (d : Data) (b : ℕ) : Prop where
  p : 0 < d.p
  modulus : d.p ≤ 2^b
  length : d.length ≤ 2^b
  coeff : d.coeff.natAbs ≤ 2^b
  digit : ∀ i < d.length, d.digit i ≤ 2^b
  num : ∀ i < d.length, (d.entry i).num.natAbs ≤ 2^b
  den : ∀ i < d.length, (d.entry i).den ≤ 2^b

private theorem residue_le {d : Data} {b : ℕ} (h : InputBounds d b) (i : ℕ) :
    (d.residue i).natAbs ≤ 2^b := by
  have hp : 0 < (d.p : ℤ) := by exact_mod_cast h.p
  have low : 0 ≤ d.residue i := Int.emod_nonneg _ hp.ne'
  have high : d.residue i < (d.p : ℤ) := Int.emod_lt_of_pos _ hp
  have ub := h.modulus
  omega

private theorem raw_bounds {d : Data} {b : ℕ} (h : InputBounds d b) :
    ∀ i ≤ d.length, (d.raw i).1.natAbs ≤ i*(2^b)^(i+1) ∧
      (d.raw i).2 ≤ (2^b)^i := by
  intro i
  induction i with
  | zero => intro _; simp [Data.raw]
  | succ i ih =>
    intro hi
    have lt : i < d.length := by omega
    obtain ⟨num,den⟩ := ih lt.le
    have qn := h.num i lt
    have qd := h.den i lt
    have v := residue_le h i
    constructor
    · simp only [Data.raw]
      calc
        _ ≤ (d.raw i).1.natAbs*(d.entry i).den +
            (d.entry i).num.natAbs*(d.residue i).natAbs*(d.raw i).2 := by
          simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
            Int.natAbs_add_le ((d.raw i).1 * (d.entry i).den)
              ((d.entry i).num * d.residue i * (d.raw i).2)
        _ ≤ i*(2^b)^(i+1)*2^b + (2^b)*(2^b)*(2^b)^i :=
          Nat.add_le_add (Nat.mul_le_mul num qd) (Nat.mul_le_mul (Nat.mul_le_mul qn v) den)
        _ = (i+1)*(2^b)^(i+1+1) := by
          simp only [pow_succ (2^b) i, pow_succ (2^b) (i+1)]
          ring
    · simp only [Data.raw, pow_succ]
      exact Nat.mul_le_mul den qd

def rawBound (length b : ℕ) := (2^b)^(length+3)

theorem rawBound_size (length b : ℕ) : (rawBound length b).size = b*(length+3)+1 := by
  rw [rawBound, ← pow_mul, Nat.size_pow]

theorem widths_of_input {d : Data} {w : Window} {b : ℕ} (h : InputBounds d b)
    (width : b*(d.length+3)+1 ≤ (w.env 0).width) :
    Widths d w (rawBound d.length b) := by
  let M := 2^b
  let K := rawBound d.length b
  have pos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have up {i : ℕ} (hi : i ≤ d.length+3) : M^i ≤ K := Nat.pow_le_pow_right pos hi
  have a1 : M ≤ K := by simpa only [pow_one] using up (i := 1) (by omega)
  have a2 : M*M ≤ K := by simpa only [pow_two] using up (i := 2) (by omega)
  have a3 : ∀ i ≤ d.length, M*M*M^i ≤ K := by
    intro i hi
    rw [← pow_two, ← pow_add]
    exact up (by omega)
  have kw : K.size ≤ (w.env 0).width := by simpa only [K,rawBound_size] using width
  have word {z : ℤ} (hz : z.natAbs ≤ K) : bits z ≤ (w.env 0).width :=
    (Nat.size_le_size hz).trans kw
  have natWord {z : ℕ} (hz : z ≤ K) : addressBits z ≤ (w.env 0).width :=
    (Nat.size_le_size hz).trans kw
  refine ⟨natWord (h.modulus.trans a1),word (h.coeff.trans a1),
    fun i hi => natWord ((h.digit i hi).trans a1),?_,?_,?_,?_,kw⟩
  · intro i hi
    apply word
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (h.digit i hi) h.coeff).trans a2
  · intro i hi
    dsimp only
    intro z hz
    obtain ⟨num,den⟩ := raw_bounds h i hi.le
    have ni : i ≤ M := hi.le.trans h.length
    have numerator : (d.raw i).1.natAbs ≤ M^(i+2) :=
      num.trans (by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_right (M^(i+1)) ni)
    have numWord := word (numerator.trans (up (by omega)))
    have denWord : bits ((d.raw i).2 : ℤ) ≤ (w.env 0).width :=
      natWord (den.trans (up (by omega)))
    have inputDen : bits ((d.entry i).den : ℤ) ≤ (w.env 0).width :=
      natWord ((h.den i hi).trans a1)
    have res := residue_le h i
    have resWord := word (res.trans a1)
    have term : ((d.entry i).num*d.residue i).natAbs ≤ M*M := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (h.num i hi) res
    have mulTerm := word (term.trans a2)
    have mulDen : bits ((d.entry i).num*d.residue i*(d.raw i).2) ≤ (w.env 0).width := by
      apply word
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul term den).trans (a3 _ hi.le)
    have product : bits ((d.raw i).1*(d.entry i).den) ≤ (w.env 0).width := by
      apply word
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul numerator (h.den i hi)).trans (by rw [← pow_succ]; exact up (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [numWord,denWord,(word ((h.num i hi).trans a1)),inputDen,resWord,mulTerm,mulDen,product]
  · have raw := (raw_bounds h d.length le_rfl).1
    exact raw.trans ((Nat.mul_le_mul_right _ h.length).trans (by
      rw [Nat.mul_comm]
      rw [← pow_succ]
      exact up (by omega)))
  · have raw := (raw_bounds h d.length le_rfl).2
    exact (Nat.mul_le_mul raw h.modulus).trans (by rw [← pow_succ]; exact up (by omega))

end LinftySVP.Layered.Main.Impl.Gamma.Row
