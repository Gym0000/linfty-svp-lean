import LinftySVP.Layered.Impl.ExactSmall.Enumerate
import LinftySVP.Layered.Proofs.C14.Cost

/-! Debit the physical scan against the individual C14 probes. The exit
transfer has two more instructions than the one-unit model exit; setup
covers that difference before the scan starts. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm C5 FasterSVP.GDD26 Preprocessing
open private C14.work_bind C14.work_arithmetic from LinftySVP.Layered.Proofs.C14.Cost

/-- Matrix size counts the actual encoded denominators and numerators. -/
def rationals {n} (A : Mat n n) := (List.ofFn fun i => List.ofFn (A i)).flatten
def common (xs : List ℚ) := (xs.map Rat.den).prod
def integer (D : ℕ) (x : ℚ) : ℤ := x.num * (↑(D / x.den) : ℤ)
def integral {n} (A : Mat n n) (i j : Fin n) := integer (common (rationals A)) (A i j)
def capacity {n} (A : Mat n n) := 2 ^ (2*size A + (C14.count n).size + n.size + 4)

theorem common_pos (xs : List ℚ) : 0 < common xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos x.den_pos ih

theorem den_divides (xs : List ℚ) {x : ℚ} (h : x ∈ xs) : x.den ∣ common xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact dvd_mul_right .. 
    · exact dvd_mul_of_dvd_right (ih ht) _

theorem integral_scaled {n} (A : Mat n n) : Scaled A (integral A) (common (rationals A)) := by
  intro i j
  have mem : A i j ∈ rationals A := List.mem_flatten.mpr ⟨List.ofFn (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,
    List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  have eqn := Nat.div_mul_cancel (den_divides _ mem)
  let x := A i j
  let D := common (rationals A)
  have exactDiv : ((D / x.den : ℕ) : ℚ) * x.den = D := by exact_mod_cast eqn
  change (integer D x : ℚ) = D*x
  calc
    _ = (x.num : ℚ) * ((D / x.den : ℕ) : ℚ) := by simp only [integer,Int.cast_mul,Int.cast_natCast]
    _ = D*((x.num : ℚ)/x.den) := by
      field_simp
      linear_combination (x.num : ℚ) * exactDiv
    _ = _ := by rw [Rat.num_div_den]

theorem common_le_pow (xs : List ℚ) : common xs ≤ 2^((xs.map (fun x => x.den.size)).sum) := by
  induction xs with
  | nil => simp [common]
  | cons x xs ih =>
    simp only [common,List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le ih

theorem common_bound {n} (A : Mat n n) : common (rationals A) ≤ 2^size A := by
  apply (common_le_pow _).trans
  apply Nat.pow_le_pow_right (by decide)
  have eqn : ((rationals A).map (fun x => x.den.size)).sum = ∑ i, ∑ j, (A i j).den.size := by
    simp [rationals,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [eqn,Encoding.size_eq_sum]
  have e : (∑ i, ∑ j, (A i j).den.size) ≤ ∑ i, ∑ j, (encRat (A i j)).length := by
    gcongr with i j; rw [Encoding.encRat_length]; omega
  omega

theorem coordinate_bound {n} (A : Mat n n) (i j : Fin n) : (integral A i j).natAbs ≤ 2^(2*size A) := by
  have hw := matrix_entry_encoding_length_le A i j
  change (encRat (A i j)).length ≤ size A at hw
  rw [Encoding.encRat_length] at hw
  have num : (A i j).num.natAbs ≤ 2^size A := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show 2*size A = size A + size A by omega,pow_add]
  exact (show (integral A i j).natAbs = (A i j).num.natAbs*(common (rationals A)/(A i j).den) by
    simp only [integral,integer,Int.natAbs_mul,Int.natAbs_natCast]) ▸
    Nat.mul_le_mul num ((Nat.div_le_self ..).trans (common_bound A))

theorem row_capacity {n} (A : Mat n n) (hn : 0 < n) (i : Fin n) :
    C14.radius n * mass (List.ofFn (integral A i)) ≤ capacity A := by
  have b : C14.radix n ≤ C14.count n := Nat.le_self_pow hn.ne' _
  have r : C14.radius n ≤ 2^(C14.count n).size := (show C14.radius n ≤ C14.radix n by
    unfold C14.radix; omega).trans (b.trans (Nat.lt_size_self _).le)
  have row : mass (List.ofFn (integral A i)) ≤ n * 2^(2*size A) := by
    simp only [mass,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => coordinate_bound A i j))
  calc
    _ ≤ 2^(C14.count n).size * (2^n.size * 2^(2*size A)) :=
      Nat.mul_le_mul r (row.trans (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le))
    _ ≤ capacity A := by unfold capacity; rw [← pow_add,← pow_add]; apply Nat.pow_le_pow_right (by decide); omega

theorem common_capacity {n} (A : Mat n n) : common (rationals A) ≤ capacity A :=
  (common_bound A).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem dimensionCounter_width (n : ℕ) : (C14.count n).size ≤ 20*(n+2)^3 := by
  have h := Implementation.addressBits_pow_le (C14.radix n) n
  have b := Implementation.MatrixParsing.addressBits_add_le (2*C14.radius n) 1
  have t := Implementation.addressBits_mul_le 2 (C14.radius n)
  have r := Implementation.addressBits_mul_le (C14.projectionFactor n) ((n+1)^n)
  have p := Implementation.addressBits_mul_le (n+1) (2^n)
  have a := Implementation.addressBits_pow_le (n+1) n
  have z := Implementation.addressBits_pow_le 2 n
  have v := Implementation.MatrixParsing.addressBits_le_value (n+1)
  have radiusBound : addressBits (C14.radius n) ≤ (n+1)+(n*2+1)+(n*(n+1)+1) := by
    change addressBits (C14.radius n) ≤ _ at r
    change addressBits (C14.projectionFactor n) ≤ _ at p
    have av := Nat.mul_le_mul_left n v
    simp only [show addressBits 2 = 2 from rfl] at z
    omega
  change addressBits (C14.radix n) ≤ _ at b
  simp only [show addressBits 2 = 2 from rfl,show addressBits 1 = 1 from rfl] at t b
  change addressBits (C14.count n) ≤ _ at h
  exact h.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1).trans (by nlinarith))

private theorem fee_lower {x w : ℕ} (h : x ≤ w) : 64*(x+2)^2 ≤ arithmeticFee w := by
  unfold arithmeticFee
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : x+2 ≤ w+2) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem probe_paid {n} (A : Mat n n) (a b : C14.Code n) :
    Enumerate.probeSteps n ≤ (C14.visit A a b).work := by
  unfold C14.visit
  rw [C14.work_arithmetic]
  exact (show Enumerate.probeSteps n ≤ 64*(n+2)^2 by unfold Enumerate.probeSteps; nlinarith).trans
    (fee_lower (by unfold C5.width; omega))

theorem scan_paid {n} (A : Mat n n) (k : ℕ) (hk : k ≤ C14.count n) (state : C5.Run (C14.Code n)) :
    state.work + Enumerate.probeSteps n * k + 1 ≤ (C14.scanFrom A k hk state).work := by
  induction k generalizing state with
  | zero =>
    simp [C14.scanFrom,C5.Run.work]
  | succ k ih =>
    let c : C14.Code n := ⟨k,hk⟩
    have tail := ih (by omega) (state >>= fun b => C14.visit A b c)
    rw [C14.work_bind] at tail
    have cost := probe_paid A state.out c
    rw [C14.scanFrom,Nat.mul_succ]
    exact le_trans (by omega) tail

end LinftySVP.Layered.Main.Impl.ExactSmall
