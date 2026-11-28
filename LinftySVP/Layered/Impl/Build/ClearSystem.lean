import LinftySVP.Layered.Impl.Build.CoordinateRows
import LinftySVP.Layered.Impl.Build.Quotient

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Model Kit
open scoped Matrix BigOperators
open Implementation.MatrixParsing (matrixValues matrixValues_length)
open private Candidate.matrix_fraction_val Candidate.matrix_index Candidate.IntegerPreimage.den_dvd
  Candidate.IntegerPreimage.den_positive Candidate.IntegerPreimage.cleared_cast Candidate.IntegerPreimage.cleared_magnitude
  Candidate.IntegerPreimage.den_product_bound from LinftySVP.Layered.Impl.Candidate

def commonDen {n : ℕ} (A : RationalBasis n) (v c : Vec n) :=
  denProduct (matrixValues A)*denProduct (List.ofFn v)*denProduct (List.ofFn c)
def intMatrix {n} (D : ℕ) (A : RationalBasis n) : Matrix (Fin n) (Fin n) ℤ := fun i j => clearedWord D (A i j)
def intRhs {n} (D : ℕ) (v c : Vec n) : Fin n → ℤ := fun i => difference D (v i) (c i)
def denBits (n T : ℕ) := (n*n+2*n)*T
def intBits (n T : ℕ) := T+denBits n T+1
def outBound (n T : ℕ) := 2^(intBits n T+n+1)

theorem matrix_mem {n} (A : RationalBasis n) (i j : Fin n) : A i j ∈ matrixValues A := by
  have h := Candidate.matrix_fraction_val A i j
  exact h ▸ List.getElem_mem (l := matrixValues A) (n := i.val*n+j.val) (by
    rw [matrixValues_length]; exact Candidate.matrix_index i j)

theorem input_list {n T} (A : RationalBasis n) (h : ∀ i j, smallPair (A i j) T) :
    ∀ q ∈ matrixValues A, smallPair q T := by
  intro q hq
  obtain ⟨row,hr,member⟩ := List.mem_flatten.mp hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp member
  exact hj ▸ h i j

theorem common_pos {n} (A : RationalBasis n) (v c : Vec n) : 0 < commonDen A v c :=
  Nat.mul_pos (Nat.mul_pos (Candidate.IntegerPreimage.den_positive _) (Candidate.IntegerPreimage.den_positive _))
    (Candidate.IntegerPreimage.den_positive _)

theorem common_bound {n T} (A : RationalBasis n) (v c : Vec n) (m : ∀ i j, smallPair (A i j) T)
    (l : ∀ i, smallPair (v i) T) (r : ∀ i, smallPair (c i) T) : commonDen A v c ≤ 2^(denBits n T) := by
  have la (f : Vec n) (h : ∀ i, smallPair (f i) T) : denProduct (List.ofFn f) ≤ 2^(n*T) := by
    apply (Candidate.IntegerPreimage.den_product_bound (qs := List.ofFn f) (T := T) (by
      intro q hq; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq; exact h i)).trans
    simp
  have mat : denProduct (matrixValues A) ≤ 2^(n*n*T) := by
    simpa only [denProduct,matrixValues_length] using Candidate.IntegerPreimage.den_product_bound (input_list A m)
  have product := Nat.mul_le_mul (Nat.mul_le_mul mat (la v l)) (la c r)
  unfold commonDen denBits
  apply product.trans_eq
  rw [← pow_add,← pow_add]; congr 1; ring

theorem representations {n} (A : RationalBasis n) (v c : Vec n) :
    let D := commonDen A v c
    (∀ i j, ((intMatrix D A i j : ℤ):ℚ) = D*A i j) ∧
    (∀ i, ((intRhs D v c i : ℤ):ℚ) = D*(v i-c i)) := by
  let M := denProduct (matrixValues A)
  let L := denProduct (List.ofFn v)
  let R := denProduct (List.ofFn c)
  have mat (i j) : (A i j).den ∣ M := Candidate.IntegerPreimage.den_dvd _ _ (matrix_mem A i j)
  have vec (z : Vec n) (i) : (z i).den ∣ denProduct (List.ofFn z) :=
    Candidate.IntegerPreimage.den_dvd _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  constructor
  · intro i j; exact Candidate.IntegerPreimage.cleared_cast _ _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mat i j) L) R)
  · intro i
    have vl : (v i).den ∣ commonDen A v c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (vec v i) M) R
    have vc : (c i).den ∣ commonDen A v c := dvd_mul_of_dvd_right (vec c i) (M*L)
    change ((clearedWord _ (v i)-clearedWord _ (c i) : ℤ) : ℚ) = _
    rw [Int.cast_sub,Candidate.IntegerPreimage.cleared_cast _ _ vl,Candidate.IntegerPreimage.cleared_cast _ _ vc,mul_sub]

theorem regular_int {n} (A : RationalBasis n) (v c : Vec n) (reg : A.det ≠ 0) :
    (intMatrix (commonDen A v c) A).det ≠ 0 := by
  let D := commonDen A v c
  let C := intMatrix D A
  have mat : C.map (Int.castRingHom ℚ) = (D : ℚ) • A := by ext i j; exact (representations A v c).1 i j
  have pos := common_pos A v c
  intro h
  have e := (Int.castRingHom ℚ).map_det C
  change (C.det:ℚ) = (C.map (Int.castRingHom ℚ)).det at e
  rw [mat,Matrix.det_smul,show C.det=0 from h,Int.cast_zero] at e
  exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast pos.ne')) reg) e.symm

theorem integer_bounds {n T} (A : RationalBasis n) (v c : Vec n) (m : ∀ i j, smallPair (A i j) T)
    (l : ∀ i, smallPair (v i) T) (r : ∀ i, smallPair (c i) T) :
    let D := commonDen A v c
    (∀ i j, (intMatrix D A i j).natAbs ≤ 2^(intBits n T)) ∧
      ∀ i, (intRhs D v c i).natAbs ≤ 2^(intBits n T) := by
  have dh := common_bound A v c m l r
  have two : 2^(intBits n T) = 2^(T+denBits n T)*2 := by rw [intBits,pow_succ]
  constructor
  · intro i j
    exact (Candidate.IntegerPreimage.cleared_magnitude _ dh (m i j)).trans (by rw [two]; omega)
  · intro i
    have hl := Candidate.IntegerPreimage.cleared_magnitude _ dh (l i)
    have hr := Candidate.IntegerPreimage.cleared_magnitude _ dh (r i)
    apply (Int.natAbs_sub_le ..).trans
    exact (Nat.add_le_add hl hr).trans_eq (by rw [two]; omega)

end LinftySVP.Layered.Main.Impl.Build.RightCore
