import LinftySVP.Layered.Impl.Prime.MatrixCopy

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

namespace Bird

abbrev Values := ℕ → ℕ → ℤ
def table (a : Input) : Array ℤ := (matrixWords a).toArray
theorem table_size (a : Input) : (table a).size = a.n*a.n := by simp [table,matrixWords,entries_length]

private theorem matrixWords_eq (a : Input) : matrixWords a =
    List.ofFn (fun k : Fin (a.n*a.n) => integers a.B k.divNat k.modNat) := by
  rw [List.ofFn_mul']
  simp only [matrixWords,entries,List.map_flatten,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change scaled (denominator a.B) (a.B i j) = integers a.B (Fin.mkDivMod i j).divNat (Fin.mkDivMod i j).modNat
  rw [Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]; rfl

theorem table_eq (a : Input) : Matrix.ofArray (table a) (table_size a) = integers a.B := by
  classical
  have eqn : table a = Array.ofFn (fun k : Fin (a.n*a.n) => integers a.B k.divNat k.modNat) := by
    simp [table,matrixWords_eq]
  have bridge (arr : Array ℤ) (len : arr.size = a.n*a.n) (e : arr = Array.ofFn (fun k : Fin (a.n*a.n) => integers a.B k.divNat k.modNat)) :
      Matrix.ofArray arr len = integers a.B := by
    subst arr; exact Matrix.ofArray_ofFn _
  exact bridge _ (table_size a) eqn

def valuesAt (a : Input) (t : ℕ) : Values :=
  (BirdDet.stepEntry a.n (table a))^[t] (BirdDet.get a.n (table a))

theorem last (a : Input) : ((valuesAt a (a.n-1)) 0 0).natAbs = (integers a.B).det.natAbs := by
  have aux {k : ℕ} (A : Array ℤ) (hs : A.size = (k+1)*(k+1)) :=
    bird_value A hs
  have result (j : ℕ) (arr : Array ℤ) (size : arr.size = j*j) (pos : 0 < j) :
      (((BirdDet.stepEntry j arr)^[j-1] (BirdDet.get j arr)) 0 0).natAbs = (Matrix.ofArray arr size).det.natAbs := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact aux arr size
  exact (result _ _ (table_size a) a.valid.1).trans (congrArg (fun z => z.det.natAbs) (table_eq a))

/-- The maximum magnitude of one row-major matrix stored in the three buffers. -/
def magnitude (n : ℕ) (F : Values) (M : ℕ) :=
  ∀ i < n, ∀ j < n, (F i j).natAbs ≤ M

theorem index_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : n*i+j < n*n := by
  have h := Nat.mul_le_mul_left n (show i+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at h; omega

theorem bounded_sum (n start M : ℕ) (f : ℕ → ℤ) (bound : ∀ i < n, (f i).natAbs ≤ M) :
    (BirdDet.sumFrom n start f).natAbs ≤ (n-start)*M := by
  induction start using BirdDet.sumFrom_induct n with
  | stop l h => rw [BirdDet.sumFrom_stop _ _ _ h]; simp
  | step l h ih =>
    rw [BirdDet.sumFrom_step _ _ _ h]
    apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add (bound _ h) ih).trans_eq
    rw [show n-l = (n-(l+1))+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem step_size {n : ℕ} (A : Array ℤ) (F : Values) {U M : ℕ}
    (Avals : magnitude n (BirdDet.get n A) U) (Fvals : magnitude n F M) :
    magnitude n (BirdDet.stepEntry n A F) (2*n*(M*U)) := by
  intro i hi j hj
  have d := bounded_sum n (i+1) M (fun k => F k k) (fun k hk => Fvals _ hk _ hk)
  have b := bounded_sum n (i+1) (M*U) (fun k => F i k*BirdDet.get n A k j)
    (fun k hk => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Fvals _ hi _ hk) (Avals _ hk _ hj))
  rw [BirdDet.stepEntry_eq]
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_neg]
  apply (Nat.add_le_add (Nat.mul_le_mul d (Avals _ hi _ hj)) b).trans
  calc ((n-(i+1))*M)*U+(n-(i+1))*(M*U) = (n-(i+1))*(2*(M*U)) := by ring
       _ ≤ n*(2*(M*U)) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
       _ = _ := by ring

private theorem den_size (a : Input) : (denominator a.B).size ≤ a.S+1 := by
  have products (xs : List ℚ) : (xs.map Rat.den).prod.size ≤ scanCost xs+1 := by
    induction xs with
    | nil => simp [scanCost]
    | cons q xs ih =>
      have eqn : scanCost (q::xs) = pairCost q+scanCost xs := by simp [scanCost]
      have h := Implementation.addressBits_mul_le q.den (xs.map Rat.den).prod
      change (q.den*(xs.map Rat.den).prod).size ≤ q.den.size+(xs.map Rat.den).prod.size at h
      simp only [List.map_cons,List.prod_cons,eqn,pairCost]; omega
  have e : ((entries a.B).map Rat.den).prod = denominator a.B := by
    simp [entries,denominator,List.map_flatten,List.map_ofFn,List.prod_flatten,List.prod_ofFn,Function.comp_def]
  have h := products (entries a.B); rw [e] at h
  have size := scan_cost_eq a; omega

def unit (a : Input) := 2^(2*a.S+3)
def growth (a : Input) := 2*(a.n+1)*unit a
def bound (a : Input) (t : ℕ) := (growth a)^(t+1)

theorem matrix_bound (a : Input) : magnitude a.n (BirdDet.get a.n (table a)) (unit a) := by
  intro i hi j hj
  have idx := index_lt hi hj
  have len : (matrixWords a).length = a.n*a.n := by simp [matrixWords,entries_length]
  have mem : (matrixWords a)[a.n*i+j]'(by omega) ∈ matrixWords a := List.getElem_mem _
  obtain ⟨q,hq,eqn⟩ := List.mem_map.mp mem
  have size := scan_cost_eq a
  have item : pairCost q ≤ scanCost (entries a.B) := List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have prod := Implementation.addressBits_mul_le q.num.natAbs (denominator a.B/q.den)
  have dd := (Nat.size_le_size (Nat.div_le_self (denominator a.B) q.den)).trans (den_size a)
  change (q.num.natAbs*(denominator a.B/q.den)).size ≤ q.num.natAbs.size+(denominator a.B/q.den).size at prod
  have h : (scaled (denominator a.B) q).natAbs.size ≤ 2*a.S+3 := by
    simp only [scaled,Int.natAbs_mul,Int.natAbs_natCast]; dsimp [pairCost] at item; omega
  rw [BirdDet.get_eq]
  have eq : (table a).getD (a.n*i+j) 0 = (matrixWords a)[a.n*i+j]'(by omega) := by
    simp [Array.getD,table,show a.n*i+j < (matrixWords a).length by omega]
  rw [eq,← eqn]
  exact (Nat.size_le.mp h).le

theorem iter_bound (a : Input) (t : ℕ) : magnitude a.n (valuesAt a t) (bound a t) := by
  induction t with
  | zero =>
    intro i hi j hj
    exact (matrix_bound a i hi j hj).trans (by
      change unit a ≤ growth a ^ 1
      rw [pow_one]; exact Nat.le_mul_of_pos_left _ (by positivity))
  | succ t ih =>
    intro i hi j hj
    have next := step_size (table a) (valuesAt a t) (matrix_bound a) ih i hi j hj
    change _ ≤ (growth a)^((t+1)+1)
    rw [pow_succ]
    have e : valuesAt a (t+1) i j = BirdDet.stepEntry a.n (table a) (valuesAt a t) i j := by
      simp [valuesAt,Function.iterate_succ_apply']
    rw [e]
    calc _ ≤ 2*a.n*(bound a t*unit a) := next
         _ ≤ 2*(a.n+1)*(bound a t*unit a) := by gcongr; omega
         _ = _ := by simp only [bound,growth]; ring

/-- One common word envelope for all diagonal tails, dot products and
intermediate products, including the last Bird iteration. -/
theorem bound_word (a : Input) {w : Window} (width : stdWidth a ≤ w.width) {t : ℕ} (ht : t ≤ a.n) :
    bits ((bound a (t+1) : ℕ) : ℤ) ≤ (w.env 0).width := by
  let x := a.n+a.S+payloadBits a+2
  have base : 2 ≤ x := by dsimp [x]; omega
  have dim : a.n+2 ≤ x := by dsimp [x]; omega
  have sz : a.S ≤ x := by dsimp [x]; omega
  have lenN := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.n+1))
  have uu : addressBits (unit a) = 2*a.S+4 := by change (2^(2*a.S+3)).size = _; rw [Nat.size_pow]
  have f := Implementation.addressBits_mul_le 2 (a.n+1)
  have g := Implementation.addressBits_mul_le (2*(a.n+1)) (unit a)
  have hb := Implementation.addressBits_pow_le (growth a) (t+1+1)
  change addressBits (growth a) ≤ addressBits (2*(a.n+1)) + addressBits (unit a) at g
  change addressBits (a.n+1) ≤ a.n+1 at lenN
  have small : addressBits (growth a) ≤ 8*x := by rw [uu] at g; rw [show addressBits 2 = 2 by decide] at f; omega
  have e : t+1+1 ≤ x := by omega
  have prod := Nat.mul_le_mul e small
  have x2 : x^2 ≤ x^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have positive : 1 ≤ x^6 := Nat.one_le_pow 6 x (by omega)
  change addressBits ((growth a)^(t+1+1)) ≤ w.width+addressBits (max w.hi 0)+2
  change 100*x^6 ≤ w.width at width
  rw [show x*(8*x) = 8*x^2 by ring] at prod
  omega

end Bird
end LinftySVP.Layered.Main.Impl.Prime.Prepare
