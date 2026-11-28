import LinftySVP.Layered.Impl.Build.RightCore

/-! Interpret the signed scalar and numerators written by the Gram/adjugate kernel.
Common-denominator clearing preserves both the sign decision and the canonical right result. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open scoped BigOperators Matrix

private theorem cast_mulVec {n} (C : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (i : Fin n) :
    ((C.mulVec x i : ℤ) : ℚ) = (C.map (Int.castRingHom ℚ)).mulVec (fun j => (x j : ℚ)) i := by
  simp [Matrix.mulVec,dotProduct]

/-- Both integer arrays use the same positive denominator. The scalar may be negative. -/
theorem signed_quotient {n} (A : RationalBasis n) (w : Vec n) (C : Matrix (Fin n) (Fin n) ℤ)
    (y : Fin n → ℤ) (D : ℕ) (positive : 0 < D) (hn : 0 < n) (det : C.det ≠ 0) (hA : A.det ≠ 0)
    (matrix : ∀ i j, (C i j : ℚ) = D*A i j) (vector : ∀ i, (y i : ℚ) = D*w i) (i : Fin n) :
    (numerators C y i : ℚ) = (denominator C hn : ℚ) * (rationalInverse A).mulVec w i := by
  let d := denominator C hn
  let z : Vec n := fun j => (numerators C y j : ℚ)
  have mEq : C.map (Int.castRingHom ℚ) = (D : ℚ) • A := by ext u v; exact matrix u v
  have scaled (j : Fin n) : (D : ℚ) * A.mulVec z j = (d : ℚ) * ((D : ℚ)*w j) := by
    have e := congrArg (fun v : Fin n → ℤ => (v j : ℚ)) (equation C y hn det).2
    change ((C.mulVec (numerators C y) j : ℤ) : ℚ) = ((d*y j : ℤ) : ℚ) at e
    rw [cast_mulVec,mEq,Matrix.smul_mulVec,Int.cast_mul,vector] at e
    exact e
  have out : A.mulVec z = (d : ℚ) • w := by
    funext j
    exact mul_left_cancel₀ (show (D : ℚ) ≠ 0 by exact_mod_cast positive.ne') (by
      change (D : ℚ)* A.mulVec z j = (D : ℚ)*((d : ℚ)*w j)
      rw [scaled j]; ring)
  have e := congrArg (rationalInverse A).mulVec out
  have inv : rationalInverse A * A = 1 := by
    rw [rationalInverse_eq,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Matrix.mulVec_smul] at e
  exact congrFun e i

theorem mask_correct {n} (A : RationalBasis n) (w : Vec n) (C : Matrix (Fin n) (Fin n) ℤ)
    (y : Fin n → ℤ) (D : ℕ) (positive : 0 < D) (hn : 0 < n) (det : C.det ≠ 0) (hA : A.det ≠ 0)
    (matrix : ∀ i j, (C i j : ℚ) = D*A i j) (vector : ∀ i, (y i : ℚ) = D*w i) (i : Fin n) :
    numerators C y i * denominator C hn < 0 ↔ (rationalInverse A).mulVec w i < 0 := by
  have num := signed_quotient A w C y D positive hn det hA matrix vector i
  have nz : (denominator C hn : ℚ) ≠ 0 := by exact_mod_cast (equation C y hn det).1
  have pos := sq_pos_of_ne_zero nz
  have eqn : ((numerators C y i * denominator C hn : ℤ) : ℚ) =
      (rationalInverse A).mulVec w i * (denominator C hn : ℚ)^2 := by rw [Int.cast_mul,num]; ring
  exact (show _ ↔ ((numerators C y i * denominator C hn : ℤ) : ℚ) < 0 by exact_mod_cast Iff.rfl).trans
    (by rw [eqn,mul_neg_iff]; simp [pos,not_lt_of_ge pos.le])

end LinftySVP.Layered.Main.Impl.Build.RightCore
