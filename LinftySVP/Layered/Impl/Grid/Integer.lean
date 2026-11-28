import LinftySVP.Layered.Impl.Grid.Model
import Mathlib.Data.Nat.GCD.Basic

/-! Integer data used by the shift. Reducing the inverse entries to a
common numerator matrix permits one gcd scan before the draw. After the
draw there are two integer matrix-vector products and one normalization per
output coordinate. All divisions for the floors have a positive divisor. -/

namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Model
open scoped BigOperators

abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev ZVec (n : ℕ) := Fin n → ℤ

def flat {n} (A : ZMat n) := (List.ofFn fun i => List.ofFn (A i)).flatten

structure IntegerForm {n} (d : GridData n) where
  basis : ZMat n
  scale : ℕ
  scale_pos : 0 < scale
  basis_entry : ∀ i j, (basis i j : ℚ) = (scale : ℚ) * d.gamma.basis i j
  coeff : ZMat n
  divisor : ℕ
  divisor_pos : 0 < divisor
  inv_entry : ∀ i j, (coeff i j : ℚ) / divisor = rationalInverse d.gamma.basis i j * d.delta

def commonFactor (xs : List ℤ) (D : ℕ) := xs.foldl (fun g z => g.gcd z.natAbs) D

theorem commonFactor_dvd (xs : List ℤ) (D : ℕ) : commonFactor xs D ∣ D := by
  induction xs generalizing D with
  | nil => exact dvd_refl _
  | cons z zs ih => exact (ih _).trans (Nat.gcd_dvd_left ..)

theorem commonFactor_pos (xs : List ℤ) {D : ℕ} (h : 0 < D) : 0 < commonFactor xs D := by
  induction xs generalizing D with
  | nil => exact h
  | cons z zs ih => exact ih (Nat.gcd_pos_of_pos_left _ h)

private theorem fold_denominators (xs : List ℤ) {D g : ℕ} (hD : 0 < D) (hg : g ∣ D) :
    (xs.map (fun z => mkRat z D)).foldl (fun b q => b.lcm q.den) (D/g) =
      D / commonFactor xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons z zs ih =>
    have step : g.gcd (D.gcd z.natAbs) = g.gcd z.natAbs := by
      rw [← Nat.gcd_assoc, Nat.gcd_eq_left hg]
    simp only [List.map_cons, List.foldl_cons, Rat.den_mkRat, ite_eq_right hD.ne',
      Nat.div_lcm_eq_div_gcd hg (Nat.gcd_dvd_left D z.natAbs), step]
    exact ih ((Nat.gcd_dvd_left g z.natAbs).trans hg)

private theorem map_flat {n} {α} (A : ZMat n) (f : ℤ → α) :
    (flat A).map f = (List.ofFn (fun i => List.ofFn (fun j => f (A i j)))).flatten := by
  simp [flat, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem period_eq {n} {d : GridData n} (f : IntegerForm d) :
    period d = f.divisor / commonFactor (flat f.coeff) f.divisor := by
  have rows : ((entries (rationalInverse d.gamma.basis)).map (· * d.delta)) =
      (flat f.coeff).map (fun z => mkRat z f.divisor) := by
    simp [entries, map_flat, List.map_flatten, List.map_ofFn, Function.comp_def,
      Rat.mkRat_eq_div, f.inv_entry]
  unfold period commonDen
  rw [rows, ← Nat.div_self f.divisor_pos]
  exact fold_denominators _ f.divisor_pos (dvd_refl _)

theorem IntegerForm.radix_pos {n} {d : GridData n} (f : IntegerForm d) : 0 < period d := by
  rw [period_eq f]
  exact Nat.div_pos (Nat.le_of_dvd f.divisor_pos (commonFactor_dvd ..)) (commonFactor_pos _ f.divisor_pos)

def coords {n} {d : GridData n} (f : IntegerForm d) (x : ZVec n) : ZVec n :=
  fun i => f.coeff.mulVec x i / (f.divisor : ℤ)

def gridVector {n} (d : GridData n) (x : ZVec n) : Vec n := fun i => d.delta * x i

theorem floor_coords {n} {d : GridData n} (f : IntegerForm d) (x : ZVec n) (i : Fin n) :
    ⌊(rationalInverse d.gamma.basis).mulVec (gridVector d x) i⌋ = coords f x i := by
  have h : (rationalInverse d.gamma.basis).mulVec (gridVector d x) i =
      (f.coeff.mulVec x i : ℚ) / f.divisor := by
    simp only [Matrix.mulVec, dotProduct, gridVector, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← f.inv_entry]
    ring
  rw [h, Rat.floor_intCast_div_natCast]
  rfl

def residualNum {n} {d : GridData n} (f : IntegerForm d) (x : ZVec n) (i : Fin n) : ℤ :=
  d.delta.num * x i * f.scale - f.basis.mulVec (coords f x) i * d.delta.den

theorem reduce_eq {n} {d : GridData n} (f : IntegerForm d) (x : ZVec n) (i : Fin n) :
    reduceCoset d.gamma.basis (gridVector d x) i =
      mkRat (residualNum f x i) (d.delta.den * f.scale) := by
  have prod : (f.basis.mulVec (coords f x) i : ℚ) =
      (f.scale : ℚ) * d.gamma.basis.mulVec (fun j => (coords f x j : ℚ)) i := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, f.basis_entry,
      Finset.mul_sum, mul_assoc]
  have sc : (f.scale : ℚ) ≠ 0 := by exact_mod_cast f.scale_pos.ne'
  have de : (d.delta.den : ℚ) ≠ 0 := by exact_mod_cast d.delta.den_ne_zero
  change d.delta * (x i : ℚ) - d.gamma.basis.mulVec _ i = _
  simp only [floor_coords f x, Rat.mkRat_eq_div, residualNum, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul, prod, ← Rat.mul_den_eq_num d.delta]
  field_simp

def residues {n} (radix rank : ℕ) : ZVec n := fun i => (digit radix rank i.val : ℤ)

theorem point_eq {n} {d : GridData n} (f : IntegerForm d) (rank : ℕ) (i : Fin n) :
    point d rank i = mkRat (residualNum f (residues (period d) rank) i) (d.delta.den*f.scale) :=
  reduce_eq f _ i

end LinftySVP.Layered.Main.Impl.Grid
