import LinftySVP.Layered.Impl.Terminal.Label
import LinftySVP.Layered.Impl.Prime.Parameters

/-! Signed cleared determinants and the unreduced coordinate accumulator of
the terminal directory builder. Singular unit-column replacements are allowed. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Model
open scoped BigOperators
open Prime.Prepare (denominator integers)

def parity (n : ℕ) : ℤ := (-1)^(n-1)

theorem signed_bird {k : ℕ} (A : Array ℤ) (h : A.size = (k+1)*(k+1)) :
    ((BirdDet.stepEntry (k+1) A)^[k] (BirdDet.get (k+1) A)) 0 0 =
      parity (k+1)*(Matrix.ofArray A h).det := by
  rw [BirdDet.det_eq_birdDet A h,BirdDet.birdDet_succ]
  simp only [parity,Nat.add_sub_cancel]
  rw [← mul_assoc,← mul_pow]
  simp

def cofactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j i : Fin n) :=
  (A.updateCol j (Pi.single i 1)).det

theorem cofactor_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j i : Fin n) :
    cofactor A j i = A.adjugate j i := by
  rw [cofactor,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single_one]
  rfl

theorem cleared_coordinate (a : Input) (x z : Vec a.n) (j : Fin a.n) :
    (denominator a.B : ℚ) * (∑ i, (cofactor (integers a.B) j i : ℚ)*(x i-z i)) =
      ((integers a.B).det : ℚ)*coordinate a.B x z j := by
  let A := (Int.castRingHom ℚ).mapMatrix (integers a.B)
  let v := (rationalInverse a.B).mulVec (x-z)
  have bv : a.B.mulVec v = x-z := by
    rw [show a.B.mulVec v = (a.B * rationalInverse a.B).mulVec (x-z) from Matrix.mulVec_mulVec ..,
      rationalInverse_eq,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.valid.2),Matrix.one_mulVec]
  have av : A.mulVec v = (denominator a.B : ℚ) • (x-z) := by
    rw [show A = _ from Prime.Prepare.integer_matrix a.B,Matrix.smul_mulVec,bv]
  have adj : (Int.castRingHom ℚ).mapMatrix (integers a.B).adjugate = A.adjugate :=
    (Int.castRingHom ℚ).map_adjugate _
  have ent (i : Fin a.n) : (cofactor (integers a.B) j i : ℚ) = A.adjugate j i := by
    rw [cofactor_eq]; exact congrArg (fun M : RationalBasis a.n => M j i) adj
  have det : ((integers a.B).det : ℚ) = A.det := (Int.castRingHom ℚ).map_det _
  have row := congrArg (fun t => A.adjugate.mulVec t j) av
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul,
    Pi.smul_apply,smul_eq_mul] at row
  simp only [ent,det]
  exact row.symm

structure Fraction where
  num : ℤ
  den : ℕ

def Fraction.value (r : Fraction) : ℚ := (r.num : ℚ)/r.den

/-- This order is the sequence of multiplications and additions in the
coordinate block. Only the final scaled quotient needs a floor. -/
def addCoordinate (r : Fraction) (s : ℤ) (x z : ℚ) : Fraction :=
  let diff := x.num*z.den-z.num*x.den
  let den := x.den*z.den
  ⟨r.num*den+diff*s*r.den,r.den*den⟩

theorem addCoordinate_value (r : Fraction) (s : ℤ) (x z : ℚ) (pos : 0 < r.den) :
    (addCoordinate r s x z).value = r.value+(s : ℚ)*(x-z) := by
  simp only [addCoordinate,Fraction.value,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
    Nat.cast_mul,(Rat.mul_den_eq_num x).symm,(Rat.mul_den_eq_num z).symm]
  field_simp

def accumulate {n : ℕ} (c : Fin n → ℤ) (x z : Vec n) :=
  (List.finRange n).foldl (fun r i => addCoordinate r (c i) (x i) (z i)) ⟨0,1⟩

theorem accumulate_value {n : ℕ} (c : Fin n → ℤ) (x z : Vec n) :
    0 < (accumulate c x z).den ∧ (accumulate c x z).value = ∑ i, (c i : ℚ)*(x i-z i) := by
  have fold (is : List (Fin n)) (r : Fraction) (pos : 0 < r.den) :
      let f := is.foldl (fun r i => addCoordinate r (c i) (x i) (z i)) r
      0 < f.den ∧ f.value = r.value+(is.map (fun i => (c i : ℚ)*(x i-z i))).sum := by
    induction is generalizing r with
    | nil => simp [pos]
    | cons i is ih =>
      let next := addCoordinate r (c i) (x i) (z i)
      obtain ⟨den,value⟩ := ih next (Nat.mul_pos pos (Nat.mul_pos (x i).den_pos (z i).den_pos))
      refine ⟨den,?_⟩
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [value,show next.value = _ from addCoordinate_value r (c i) (x i) (z i) pos,add_assoc]
  have h := fold (List.finRange n) ⟨0,1⟩ (by decide)
  simpa [accumulate,Fraction.value,← List.ofFn_eq_map,List.sum_ofFn] using h

def adjustedScale (D : ℕ) (raw : ℤ) : ℤ := if raw < 0 then -(D : ℤ) else D

private theorem scale_abs (D : ℕ) (raw : ℤ) : adjustedScale D raw * raw = (D : ℤ) * raw.natAbs := by
  by_cases h : raw < 0
  · simp [adjustedScale,h,Int.ofNat_natAbs_of_nonpos h.le]
  · simp [adjustedScale,h,Int.natAbs_of_nonneg (by omega : 0 ≤ raw)]

theorem accumulated_label (a : Input) (g : Model.Gamma a.n) (x z : Vec a.n) (j : Fin a.n)
    (pivot : Model.pivot g.u = some j) (lt : g.u j < g.p) :
    let A := integers a.B
    let raw := parity a.n*A.det
    let sum := accumulate (fun i => parity a.n*cofactor A j i) x z
    let scaled := sum.num*(g.p : ℤ)*adjustedScale (denominator a.B) raw
    let den := sum.den*raw.natAbs
    (label a.B g z x : ℤ) = ((scaled / den)*Nat.gcdA (g.u j) g.p) % g.p := by
  intro A raw sum scaled den
  let : NeZero g.p := ⟨by omega⟩
  have det0 : (A.det : ℚ) ≠ 0 := by
    have hd := congrArg Matrix.det (Prime.Prepare.integer_matrix a.B)
    rw [← RingHom.map_det,Matrix.det_smul,Fintype.card_fin] at hd
    change ((integers a.B).det : ℚ) = _ at hd
    change ((integers a.B).det : ℚ) ≠ 0
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Prime.Prepare.denominator_pos a.B).ne')) a.valid.2
  have pr : parity a.n ≠ 0 := pow_ne_zero _ (by decide)
  have nr : raw ≠ 0 := mul_ne_zero pr (by exact_mod_cast det0)
  obtain ⟨pos,val⟩ := accumulate_value (fun i => parity a.n*cofactor A j i) x z
  change 0 < sum.den at pos
  change sum.value = _ at val
  simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum] at val
  have co := cleared_coordinate a x z j
  change (denominator a.B : ℚ)*(∑ i, (cofactor A j i : ℚ)*(x i-z i)) = (A.det : ℚ)*_ at co
  have scalar : (adjustedScale (denominator a.B) raw : ℚ)*(raw : ℚ) =
      (denominator a.B : ℚ)*(raw.natAbs : ℚ) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using
      congrArg (fun k : ℤ => (k : ℚ)) (scale_abs (denominator a.B) raw)
  have rawEq : (raw : ℚ) = (parity a.n : ℚ)*(A.det : ℚ) := by simp [raw]
  have sd : (sum.num : ℚ) = ((parity a.n : ℚ)*(∑ i, (cofactor A j i : ℚ)*(x i-z i)))*(sum.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast pos.ne')).mp val
  let q := ∑ i, (cofactor A j i : ℚ)*(x i-z i)
  have value : (parity a.n : ℚ)*q*(adjustedScale (denominator a.B) raw : ℚ) =
      (raw.natAbs : ℚ)*coordinate a.B x z j := by
    apply mul_left_cancel₀ det0
    calc
      _ = ((adjustedScale (denominator a.B) raw : ℚ)*(raw : ℚ))*q := by rw [rawEq]; ring
      _ = (raw.natAbs : ℚ)*((denominator a.B : ℚ)*q) := by rw [scalar]; ring
      _ = _ := by rw [show (denominator a.B : ℚ)*q = _ from co]; ring
  change (sum.num : ℚ) = ((parity a.n : ℚ)*q)*(sum.den : ℚ) at sd
  have frac : (scaled : ℚ)/(den : ℚ) = g.p*coordinate a.B x z j := by
    apply (div_eq_iff ?_).mpr
    · dsimp only [scaled,den]
      push_cast
      rw [sd]
      linear_combination (sum.den : ℚ)*(g.p : ℚ)*value
    · dsimp only [den]; exact_mod_cast Nat.mul_ne_zero pos.ne' (Int.natAbs_ne_zero.mpr nr)
  simp only [label,pivot,inverse_digit lt,← Int.cast_mul,ZMod.val_intCast]
  change (⌊(g.p : ℚ)*coordinate a.B x z j⌋*_)%_ = _
  rw [← frac, Rat.floor_intCast_div_natCast]

end LinftySVP.Layered.Main.Impl.Terminal.Label
