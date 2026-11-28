import LinftySVP.Layered.Impl.Grid.Model

/-! The integer recurrence for the scheduled mesh. The basis factor uses
an lcm, whereas the canonical width denominators contribute their product.
Both distinctions affect the sampling period. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Mesh
open Algorithm Model FasterSVP.GDD26
open scoped BigOperators

def colsDen (qs : List ℚ) (acc : ℕ) := qs.foldl (fun a q => a.lcm q.den) acc

private theorem colsDen_dvd {k : ℕ} (qs : List ℚ) (a : ℕ) :
    colsDen qs a ∣ k ↔ a ∣ k ∧ ∀ q ∈ qs, q.den ∣ k := by
  induction qs generalizing a with
  | nil => simp [colsDen]
  | cons q qs ih =>
    change colsDen qs (a.lcm q.den) ∣ k ↔ _
    rw [ih,Nat.lcm_dvd_iff]
    simp [and_assoc]

theorem basis_lcm {n} (A : RationalBasis n) : colsDen (entries A) 1 = denLcm A := by
  have iff (k : ℕ) : colsDen (entries A) 1 ∣ k ↔ denLcm A ∣ k := by
    rw [colsDen_dvd,show denLcm A = A.den from rfl,Matrix.den_dvd_iff]
    simp [entries,List.mem_flatten,List.mem_ofFn]
    constructor
    · intro h i j; exact h _ i j rfl
    · rintro h _ i j rfl; exact h i j
  exact Nat.dvd_antisymm ((iff _).mpr (dvd_refl _)) ((iff _).mp (dvd_refl _))

def widthProduct (U V : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (V/(U.gcd V)) * widthProduct (20*U) (19*V) t

def firstNum (n : ℕ) (ell : ℚ) := (n^3+1)*ell.num.natAbs
def firstDen (n : ℕ) (ell : ℚ) := n^3*ell.den

private theorem initial_width {n} (hn : 0 < n) {ell : ℚ} (he : 0 < ell) :
    (firstNum n ell : ℚ) / firstDen n ell = rationalWidth n ell 0 := by
  have pos := Rat.num_pos.mpr he
  simp [firstNum,firstDen,rationalWidth,rationalEta,abs_of_pos pos, ← Rat.mul_den_eq_num]
  field_simp

private theorem next_width {n U V j : ℕ} {ell : ℚ}
    (h : (U:ℚ)/V = rationalWidth n ell j) :
    ((20*U : ℕ):ℚ)/(19*V : ℕ) = rationalWidth n ell (j+1) := by
  have step : rationalWidth n ell (j+1) = (20/19 : ℚ)*rationalWidth n ell j := by
    simp only [rationalWidth,pow_succ]; ring
  rw [step,← h,Nat.cast_mul,Nat.cast_mul]
  push_cast
  rw [mul_div_mul_comm]

private theorem product_eq {n j U V : ℕ} {ell : ℚ} (pos : 0 < V)
    (q : (U:ℚ)/V = rationalWidth n ell j) (t : ℕ) :
    widthProduct U V t = ∏ i : Fin t, (rationalWidth n ell (j+i.val)).den := by
  induction t generalizing U V j with
  | zero => simp [widthProduct]
  | succ t ih =>
    have num : mkRat (U : ℤ) V = rationalWidth n ell j := by simpa [Rat.mkRat_eq_div] using q
    have den := congrArg Rat.den num
    simp only [Rat.den_mkRat,ite_eq_right pos.ne',Int.natAbs_natCast,Nat.gcd_comm V U] at den
    rw [widthProduct, Fin.prod_univ_succ, ih (Nat.mul_pos (by decide : 0 < 19) pos) (next_width q),den]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1]

def denominator {n} (A : RationalBasis n) (p : ℕ) (ell : ℚ) :=
  6*p*colsDen (entries A) 1*ell.den*
    widthProduct (firstNum n ell) (firstDen n ell) (computedDepth n+1)*n^10

theorem denominator_eq {n} (A : RationalBasis n) (p : ℕ) (ell : ℚ)
    (hn : 0 < n) (he : 0 < ell) :
    denominator A p ell = Implementation.meshDenominator A p ell
      (fun j : Fin (computedDepth n+1) => rationalWidth n ell j) := by
  have dp : 0 < firstDen n ell := Nat.mul_pos (pow_pos hn _) ell.den_pos
  simp only [denominator,basis_lcm,product_eq dp (initial_width hn he),Nat.zero_add,
    Implementation.meshDenominator]

theorem packet {n} (A : RationalBasis n) (p : ℕ) (ell : ℚ)
    (hn : 0 < n) (hp : 0 < p) (he : 0 < ell) :
    wordsQ (mesh A p ell) = [1,(denominator A p ell : ℤ)] := by
  rw [denominator_eq A p ell hn he]
  exact congrArg₂ List.cons (Rat.inv_natCast_num_of_pos (Implementation.meshDenominator_pos A p ell _ hn hp))
    (congrArg (fun x : ℕ => [(x : ℤ)]) (Rat.inv_natCast_den_of_pos (Implementation.meshDenominator_pos A p ell _ hn hp)))

end LinftySVP.Layered.Main.Impl.Grid.Mesh
