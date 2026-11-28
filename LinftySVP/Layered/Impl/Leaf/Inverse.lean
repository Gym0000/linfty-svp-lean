import LinftySVP.Layered.Impl.Leaf.Geometry
import LinftySVP.Layered.Impl.Prime.Parameters
import LinftySVP.Preprocessing.MatrixEncoding

/-! Formula and final physical normalization for an inverse entry obtained
from a signed determinant and its signed row-replacement determinant. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Inverse

open Algorithm Structured Kit ReduceBasis
open Prime.Prepare (denominator integers)
open scoped BigOperators

def replaced {n : ℕ} (A : RationalBasis n) (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  (integers A).updateRow j (Pi.single i 1)

def numerator {n : ℕ} (A : RationalBasis n) (i j : Fin n) : ℤ :=
  (denominator A : ℤ)*(replaced A i j).det

theorem ratio {n : ℕ} (A : RationalBasis n) (i j : Fin n) :
    (numerator A i j : ℚ)/(integers A).det = rationalInverse A i j := by
  let f := Int.castRingHom ℚ
  let D := denominator A
  have pos : (D : ℚ) ≠ 0 := by exact_mod_cast (Prime.Prepare.denominator_pos A).ne'
  have mapEq : f.mapMatrix (integers A) = (D : ℚ) • A :=
    Prime.Prepare.integer_matrix A
  have d : ((integers A).det : ℚ) = (D : ℚ)^n*A.det := by
    rw [show ((integers A).det : ℚ) = f (integers A).det from rfl,RingHom.map_det,mapEq,Matrix.det_smul]
    simp
  have c : ((replaced A i j).det : ℚ) = (D : ℚ)^(n-1)*A.adjugate i j := by
    have adj := congrArg (fun A : RationalBasis n => A i j)
      ((f.map_adjugate (integers A)).trans
        (congrArg Matrix.adjugate mapEq) |>.trans (Matrix.adjugate_smul (D : ℚ) A))
    rw [replaced,← Matrix.adjugate_apply]
    change (((integers A).adjugate i j : ℤ) : ℚ) =
      (((D : ℚ)^(Fintype.card (Fin n)-1)) • A.adjugate) i j at adj
    simpa only [Matrix.smul_apply,smul_eq_mul,Fintype.card_fin] using adj
  have power : (D : ℚ)^n = (D : ℚ)*(D : ℚ)^(n-1) := by
    conv_lhs => rw [show n = (n-1)+1 by have := i.isLt; omega, pow_succ,mul_comm]
  rw [numerator,Int.cast_mul,Int.cast_natCast]
  change (((D : ℚ)*((replaced A i j).det : ℚ))/((integers A).det : ℚ)) =
    A.det⁻¹*A.adjugate i j
  rw [c,d,power,← mul_assoc,mul_div_mul_left _ _ (mul_ne_zero pos (pow_ne_zero _ pos)),
    div_eq_mul_inv,mul_comm]

private theorem prod_width {ι : Type} (xs : Finset ι) (f : ι → ℤ) (B : ℕ)
    (width : ∀ i ∈ xs, bits (f i) ≤ B) : bits (∏ i ∈ xs, f i) ≤ 1+xs.card*B := by
  classical
  induction xs using Finset.induction_on with
  | empty => simp [show bits (1 : ℤ) = 1 by decide]
  | insert a xs ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    have wa := width a (Finset.mem_insert_self ..)
    have ws := ih (fun i hi => width i (Finset.mem_insert_of_mem hi))
    exact (Random.bits_mul_le _ _).trans (by rw [Nat.add_mul]; omega)

theorem denominator_width {n B : ℕ} (A : RationalBasis n) (hw : ∀ i j, Rational.Width (A i j) B) :
    bits (denominator A : ℤ) ≤ 1+n*(1+n*B) := by
  simp only [denominator,Nat.cast_prod]
  have inner (i : Fin n) : bits (∏ j : Fin n, ((A i j).den : ℤ)) ≤ 1+n*B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      prod_width Finset.univ (fun j : Fin n => ((A i j).den : ℤ)) B (fun j _ => (hw i j).den)
  simpa only [Finset.card_univ,Fintype.card_fin] using
    prod_width Finset.univ (fun i : Fin n => ∏ j : Fin n, ((A i j).den : ℤ)) (1+n*B)
      (fun i _ => inner i)

theorem cleared_width {n B : ℕ} (A : RationalBasis n) (hw : ∀ i j, Rational.Width (A i j) B)
    (i j : Fin n) : bits (integers A i j) ≤ B+(1+n*(1+n*B)) := by
  unfold integers
  rw [Int.natCast_ediv]
  exact (Random.bits_mul_le _ _).trans (Nat.add_le_add (hw i j).num
    ((Implementation.bits_ediv_le _ _).trans (denominator_width A hw)))

theorem determinant_width {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hw : ∀ i j, bits (A i j) ≤ B) : bits A.det ≤ n*n+n*B+1 := by
  let f := Int.castRingHom ℚ
  have each (i j : Fin n) : |((f.mapMatrix A i j : ℚ) : ℝ)| ≤ (2 : ℝ)^B := by
    have v := Nat.size_le.mp (hw i j)
    change (A i j).natAbs < 2^B at v
    change |(((A i j : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast v.le
  have d := Preprocessing.abs_det_le_two_pow (f.mapMatrix A) B each
  rw [← RingHom.map_det] at d
  change |(((A.det : ℤ) : ℚ) : ℝ)| ≤ _ at d
  rw [Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs] at d
  have val : A.det.natAbs ≤ 2^(n*n+n*B) := by exact_mod_cast d
  rw [show bits A.det = A.det.natAbs.size from rfl]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have p : 0 < 2^(n*n+n*B) := by positivity
  omega

private def assign : Ops := [.mul 20 75 76, .const 78 0, .add 21 77 78]
def entryCode : Text := .seq (block assign) Normalize.code
def writes : Finset ℕ := {20,21,78} ∪ Normalize.writes

/-- Consume the three actual integer words and publish one canonical entry.
The total rational inverse of a singular basis uses the same zero convention. -/
theorem entry_path {w : Window} {m : Memory} {n B : ℕ} (A : RationalBasis n) (i j : Fin n)
    (D : m 75 = denominator A) (c : m 76 = (replaced A i j).det) (d : m 77 = (integers A).det)
    (Dw : bits (denominator A : ℤ) ≤ B) (cw : bits (replaced A i j).det ≤ B)
    (dw : bits (integers A).det ≤ B)
    (room : ctl < w.hi) (fit : 2*B+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w entryCode m u k ∧ k ≤ 40+30*(2*B+1) ∧ SameOutside writes m u ∧
      Rational.Pair u 10 (rationalInverse A i j) ∧ Rational.Width (rationalInverse A i j) (2*B+1) := by
  have top : 256 < w.hi := room
  have Daddr : addressBits (denominator A) ≤ B := Dw
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w assign m := by
    simp [assign,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,D,c,d]
    omega
  have touch : writesIn {20,21,78} assign m := by
    simp [assign,writesIn,Op.writeAddress,Named.Op.lower,bank]
  let s := evalBlock assign m
  have p : s 20 = numerator A i j := by
    simp [s,numerator,assign,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,D,c,d]
  have q : s 21 = (integers A).det := by
    simp [s,assign,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,d]
  have pw : bits (numerator A i j) ≤ 2*B+1 := (Random.bits_mul_le _ _).trans (by omega)
  obtain ⟨u,k,h,cap,keep,hn,hd,wn,wd⟩ :=
    Normalize.run _ _ p q _ pw (dw.trans (by omega)) (by omega) room fit
  rw [ratio] at hn hd
  exact ⟨u,3+k,(Steps.block _ safe).seq h,by omega,
    (evalBlock_frame touch).union_trans keep,⟨hn,hd⟩,⟨hn ▸ wn,hd ▸ wd⟩⟩

end LinftySVP.Layered.Main.Impl.Leaf.Inverse
