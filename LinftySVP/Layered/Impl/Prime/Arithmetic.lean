import LinftySVP.Layered.Main.Model

/-! Register-level arithmetic for the strong test. All products of residues are
reduced before the next multiplication. The correctness statements apply to
composite moduli as well as prime moduli. -/

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Model

/-- Repeated division by two returns the valuation and the odd part. -/
def splitTwos (v : ℕ) : ℕ × ℕ :=
  if h : 0 < v ∧ v % 2 = 0 then
    let sd := splitTwos (v / 2)
    (sd.1 + 1, sd.2)
  else (0, v)
termination_by v
decreasing_by omega

theorem splitTwos_spec {v : ℕ} (hv : 0 < v) :
    splitTwos v = (v.factorization 2, v / 2^(v.factorization 2)) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [splitTwos]
    split
    · rename_i even
      have pos : 0 < v / 2 := by omega
      have twice : v = (v / 2) * 2 := by omega
      have val : v.factorization 2 = (v / 2).factorization 2 + 1 := by
        calc v.factorization 2 = ((v / 2) * 2).factorization 2 := congrArg (fun j : ℕ => j.factorization 2) twice
             _ = _ := by simp [Nat.factorization_mul pos.ne' (by decide : 2 ≠ 0), Nat.prime_two.factorization_self]
      rw [ih _ (by omega) pos, val, pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
    · rename_i odd
      have hnd : ¬2 ∣ v := by omega
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Right-to-left square-and-multiply with the low bit of the exponent first. -/
def powLoop (p e b acc : ℕ) : ℕ :=
  if e = 0 then acc else
    powLoop p (e / 2) (b*b % p) (if e % 2 = 0 then acc else acc*b % p)
termination_by e
decreasing_by omega

theorem powLoop_lt {p e b acc : ℕ} (hp : 0 < p) (ha : acc < p) : powLoop p e b acc < p := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | h e ih =>
    rw [powLoop]
    split
    · exact ha
    · apply ih (e/2) (by omega)
      split
      · exact ha
      · exact Nat.mod_lt _ hp

theorem powLoop_cast (p e b acc : ℕ) :
    (powLoop p e b acc : ZMod p) = (acc : ZMod p) * (b : ZMod p)^e := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | h e ih =>
    rw [powLoop]
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [ih (e/2) (by omega), ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      split
      · rename_i even
        rw [show 2*(e/2) = e by omega]
      · rename_i odd
        rw [ZMod.natCast_mod, Nat.cast_mul]
        conv_rhs => rw [show e = 2*(e/2)+1 by omega, pow_succ]
        ring

/-- Inspect the starting residue and at most s-1 successive squares. -/
def minusChain (p x : ℕ) : ℕ → Bool
  | 0 => false
  | s+1 => decide (x = p-1) || minusChain p (x*x % p) s

private theorem minus_iff {p x : ℕ} (hp : 1 < p) (hx : x < p) :
    x = p-1 ↔ (x : ZMod p) = -1 := by
  cases p with
  | zero => omega
  | succ k =>
    constructor
    · intro eqn
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt hx, ZMod.val_neg_one]
      omega
    · intro eqn
      have e := congrArg ZMod.val eqn
      rw [ZMod.val_natCast_of_lt hx, ZMod.val_neg_one] at e
      omega

theorem minusChain_spec {p x : ℕ} (hp : 1 < p) (hx : x < p) (s : ℕ) :
    minusChain p x s = true ↔ ∃ j < s, (x : ZMod p)^(2^j) = -1 := by
  induction s generalizing x with
  | zero => simp [minusChain]
  | succ s ih =>
    rw [minusChain, Bool.or_eq_true, decide_eq_true_eq, minus_iff hp hx, ih (Nat.mod_lt _ (by omega))]
    have square : ((x*x % p : ℕ) : ZMod p) = (x : ZMod p)^2 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, sq]
    simp only [square, ← pow_mul]
    constructor
    · rintro (first | ⟨j, hj, found⟩)
      · exact ⟨0, by omega, by simpa using first⟩
      · exact ⟨j+1, by omega, by simpa only [pow_succ', Nat.mul_comm] using found⟩
    · rintro ⟨j, hj, found⟩
      cases j with
      | zero => exact Or.inl (by simpa using found)
      | succ j => exact Or.inr ⟨j, by omega, by simpa only [pow_succ', Nat.mul_comm] using found⟩

def strong (p a : ℕ) : Bool :=
  let sd := splitTwos (p-1)
  let x := powLoop p sd.2 a 1
  decide (x = 1) || minusChain p x sd.1

theorem strong_eq {p : ℕ} (hp : 1 < p) (a : ℕ) : strong p a = strongBase p a := by
  let s := (p-1).factorization 2
  let d := (p-1)/2^s
  let x := powLoop p d a 1
  have hx : x < p := powLoop_lt (by omega) hp
  have cast : (x : ZMod p) = (a : ZMod p)^d := by simp [x, powLoop_cast]
  have one : x = 1 ↔ (a : ZMod p)^d = 1 := by
    rw [← cast]
    constructor
    · intro eqn; simp [eqn]
    · intro eqn
      have val := congrArg ZMod.val eqn
      rwa [ZMod.val_natCast_of_lt hx, ← Nat.cast_one, ZMod.val_natCast_of_lt hp] at val
  apply Bool.eq_iff_iff.mpr
  unfold strong strongBase
  rw [splitTwos_spec (by omega)]
  change (decide (x = 1) || minusChain p x s) = true ↔ _
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  rw [one, minusChain_spec hp hx, cast]

end LinftySVP.Layered.Main.Impl.Prime
