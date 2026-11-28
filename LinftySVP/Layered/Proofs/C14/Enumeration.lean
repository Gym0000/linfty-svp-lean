import LinftySVP.Layered.Proofs.C5.Arithmetic
import LinftySVP.Algorithm.Scales
import Mathlib.Algebra.BigOperators.Fin

/-! Finite, deterministic infinity-SVP search on a reduced column basis.
The first column wins ties with every code. Subsequent ties retain the first
code visited, in descending mixed-radix order. -/

namespace LinftySVP.Layered.Main.C14

open C5 Algorithm FasterSVP.GDD26
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def projectionFactor (n : ℕ) := (n + 1) * 2 ^ n
def radius (n : ℕ) := projectionFactor n * (n + 1) ^ n
def radix (n : ℕ) := 2 * radius n + 1
def count (n : ℕ) := radix n ^ n
abbrev Code (n : ℕ) := Fin (count n)

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius projectionFactor
  positivity

/-- Signed digit at a column index. The inverse equivalence uses division
by a power and a remainder, on a counter with exactly `count n` values. -/
def digits {n} (c : Code n) (i : Fin n) : ℤ :=
  ((finFunctionFinEquiv (m := radix n) (n := n)).symm c i).val - (radius n : ℤ)

/-- A coefficient tuple in the box has an explicit mixed-radix code. -/
theorem digits_cover {n} (z : Coeff n) (hz : ∀ i, (z i).natAbs ≤ radius n) :
    ∃ c : Code n, digits c = z := by
  let f (i : Fin n) : Fin (radix n) :=
    ⟨(z i + radius n).toNat, by
      have h := hz i
      obtain ⟨lo,hi⟩ := abs_le.mp (by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h))
      unfold radix
      omega⟩
  refine ⟨finFunctionFinEquiv f, ?_⟩
  funext i
  have lo := (abs_le.mp (by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (hz i)))).1
  simp only [digits, Equiv.symm_apply_apply, f]
  omega

def seed (n : ℕ) : Code n :=
  finFunctionFinEquiv fun i : Fin n =>
    (⟨radius n + (if i.val = 0 then 1 else 0), by
      have := radius_pos n
      unfold radix
      split <;> omega⟩ : Fin (radix n))

theorem digits_seed {n} (i : Fin n) :
    digits (seed n) i = if i.val = 0 then 1 else 0 := by
  simp only [digits, seed, Equiv.symm_apply_apply]
  split <;> simp_all

/-- The materialised digit column is both the multiplication operand and
the object whose encoding is charged. -/
def digitColumn {n} (c : Code n) : Mat n 1 :=
  (matrixView fun j (_ : Fin 1) => (digits c j : ℚ)).read

structure Sample (n : ℕ) where
  point : Point n
  score : ℚ
  words : ℕ

def sample {n} (A : Mat n n) (c : Code n) : Sample n :=
  let D := digitColumn c
  let V := (matrixView (A * D)).read
  let x := col V 0
  ⟨x, rationalNorm x, width D + width V⟩

theorem sample_point {n} (A : Mat n n) (c : Code n) :
    (sample A c).point = position A (digits c) := by
  simp only [sample, digitColumn, C5.ArithmeticProof.matRead, matrixView_read]
  rfl

theorem score_real {n} (A : Mat n n) (c : Code n) :
    ((sample A c).score : ℝ) = infNorm (sample A c).point :=
  rationalNorm_eq _

theorem seed_point {n} (A : Mat n n) (hn : 0 < n) :
    (sample A (seed n)).point = col A ⟨0,hn⟩ := by
  rw [sample_point]
  funext i
  let o : Fin n := ⟨0,hn⟩
  have cond (j : Fin n) : (j.val = 0) ↔ j = o := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp [position, Matrix.mulVec, dotProduct, digits_seed, cond, o, col]

/-- Recompute the incumbent as well as the trial. The charge includes both
materialised products and digit columns, the reduced matrix, and counter bits. -/
def visit {n} (A : Mat n n) (best trial : Code n) : Run (Code n) :=
  let a := sample A best
  let b := sample A trial
  arithmetic (width A + (count n).size + a.words + b.words + 1)
    (if 0 < b.score ∧ b.score < a.score then trial else best)

/-- Descending half-open interval of counters. The incumbent, fees and peak
are accumulated before the tail call. Every exit charges one operation. -/
def scanFrom {n} (A : Mat n n) : (k : ℕ) → k ≤ count n → Run (Code n) → Run (Code n)
  | 0, _, state => {state with localOps := state.localOps + 1}
  | k+1, hk, state =>
    scanFrom A k (by omega) (state >>= fun best => visit A best ⟨k,hk⟩)

def scan {n} (A : Mat n n) (k : ℕ) (hk : k ≤ count n) (best : Code n) : Run (Code n) :=
  scanFrom A k hk (pure best)

def finish {n} (A : Mat n n) (best : Code n) : Run (Point n) :=
  let x := sample A best
  arithmetic (width A + (count n).size + x.words + 1) x.point

/-- LLL, basis materialisation, the entire box scan and the final readback
use the same deterministic run for the value and operation count. -/
def runSmall {n} (B : Mat n n) : Run (Point n) := do
  let U ← lll B
  let A := (matrixView (applyChange B U)).read
  let _ ← arithmetic (width B + width (intMatrixRat U) + width A + (count n).size + 1) ()
  let best ← scan A (count n) le_rfl (seed n)
  finish A best

theorem runSmall_point {n} (B : Mat n n) :
    let A := applyChange B (lll B).out
    (runSmall B).out = (sample A (scan A (count n) le_rfl (seed n)).out).point := by
  dsimp only
  unfold runSmall
  simp only [C5.ArithmeticProof.matRead]
  rfl

private theorem visit_out {n} (A : Mat n n) (a b : Code n) :
    (visit A a b).out =
      if 0 < (sample A b).score ∧ (sample A b).score < (sample A a).score then b else a := rfl

private theorem visit_min {n} (A : Mat n n) (a b : Code n) (pos : 0 < (sample A a).score) :
    let next := (sample A (visit A a b).out).score
    0 < next ∧ next ≤ (sample A a).score ∧ (0 < (sample A b).score → next ≤ (sample A b).score) := by
  dsimp only
  rw [visit_out]
  split
  · rename_i h
    exact ⟨h.1,h.2.le,fun _ => le_rfl⟩
  · rename_i h
    exact ⟨pos,le_rfl,fun p => le_of_not_gt (fun lt => h ⟨p,lt⟩)⟩

private theorem scanFrom_min {n} (A : Mat n n) (k : ℕ) (hk : k ≤ count n) (state : Run (Code n))
    (positive : 0 < (sample A state.out).score) :
    let result := (sample A (scanFrom A k hk state).out).score
    0 < result ∧ result ≤ (sample A state.out).score ∧
      ∀ c : Code n, c.val < k → 0 < (sample A c).score → result ≤ (sample A c).score := by
  induction k generalizing state with
  | zero => exact ⟨positive,le_rfl,fun _ h => by omega⟩
  | succ k ih =>
    let c : Code n := ⟨k,hk⟩
    let next := state >>= fun a => visit A a c
    have one := visit_min A state.out c positive
    obtain ⟨pos,le,all⟩ := ih (by omega) next one.1
    refine ⟨pos,le.trans one.2.1,?_⟩
    intro u hu pu
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt | eq
    · exact all u lt pu
    · have same : u = c := Fin.ext eq
      subst u
      exact le.trans (one.2.2 pu)

/-- The search preserves a positive incumbent and dominates it and all
positive scores below the counter limit. -/
theorem scan_min {n} (A : Mat n n) (k : ℕ) (hk : k ≤ count n) (best : Code n)
    (positive : 0 < (sample A best).score) :
    let result := (sample A (scan A k hk best).out).score
    0 < result ∧ result ≤ (sample A best).score ∧
      ∀ c : Code n, c.val < k → 0 < (sample A c).score → result ≤ (sample A c).score :=
  scanFrom_min A k hk (pure best) positive

end LinftySVP.Layered.Main.C14
