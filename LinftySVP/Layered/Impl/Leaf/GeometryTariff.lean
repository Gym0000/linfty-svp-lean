import LinftySVP.Layered.Impl.Leaf.SamplerCache
import LinftySVP.Layered.Impl.Leaf.MeasuredInverse
import LinftySVP.Layered.Impl.Leaf.MeasuredSampling

/-! A smaller budget for the same geometric path, using widths of the
reachable reduced basis, offsets, mesh and rank. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.GeometryTariff

open Algorithm Model ReduceBasis Parameters Prime.Prepare
open private InverseBounds.raw_words from LinftySVP.Layered.Impl.Leaf.InverseBounds
open private MeasuredInverse.narrowed from LinftySVP.Layered.Impl.Leaf.MeasuredInverse
open private MeasuredDraw.depth_words from LinftySVP.Layered.Impl.Leaf.MeasuredDraw

def digitBits (a : Input) := min (Budgets.B a) (MeasuredSampling.bitsBound a)
def inverseBits (a : Input) :=
  min (Budgets.invBits a) (2*MeasuredInverse.determinantBits a.n (MeasuredInverse.wordBudget a)+1+6*digitBits a+3)
def forwardBits (a : Input) := inverseBits a+Rows.dotBits a.n (inverseBits a)

private theorem monotone {q : ℚ} {B C : ℕ} (x : Rational.Width q B) (y : Rational.Width q C) :
    Rational.Width q (min B C) := ⟨le_min x.num y.num,le_min x.den y.den⟩

private theorem increments (a : Input) :
    6*digitBits a+3 ≤ inverseBits a ∧ inverseBits a ≤ forwardBits a ∧
      forwardBits a ≤ Budgets.projBits a := by
  have d : digitBits a ≤ Budgets.B a := min_le_left ..
  have i : inverseBits a ≤ Budgets.invBits a := min_le_left ..
  have b := Nat.add_le_add_left (Nat.mul_le_mul_left a.n (Nat.add_le_add_right (Nat.mul_le_mul_left 2 i) 1)) 1
  refine ⟨le_min ?_ (by omega),by unfold forwardBits; omega,?_⟩
  · unfold Budgets.invBits
    omega
  · unfold forwardBits Budgets.projBits Rows.dotBits
    omega

private theorem radius_width {r a d c} (node : NodeAt r a d 0 c) :
    Rational.Width (Leaf.radius d) (MeasuredSampling.bitsBound a) := by
  have y := (MeasuredDraw.scalars node).1
  have p := MeasuredDraw.depth_words a
  let n := a.n
  let X := a.X
  let j := treeDepth n
  let B := MeasuredSampling.bitsBound a
  let W := MeasuredDraw.depthBits a
  let D := MeasuredInput.amount a
  have q : Leaf.radius d = (((widthNum n j : ℤ)*d.ell.num : ℤ) : ℚ)/
      (((widthDen n j : ℤ)*(d.ell.den : ℤ) : ℤ) : ℚ) := by
    unfold Leaf.radius
    rw [width_eq n j d.ell a.valid.1]
    conv_lhs => rw [← Rat.num_div_den d.ell]
    simp only [Int.cast_mul,Int.cast_natCast,div_mul_div_comm]
  have D' : D ≤ 10^28*X^95 :=
    (MeasuredInput.bound a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (by decide : 94 ≤ 95)))
  have W' : W ≤ 10^7*X^95 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (by decide : 6 ≤ 95))
  have one := Nat.one_le_pow 95 X a.positive
  have h : W+D ≤ B := by change _ ≤ 10^30*X^95; norm_num1 at D' W' ⊢; omega
  have m : 1 ≤ B := by change 1 ≤ 10^30*X^95; exact one.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (10:ℕ)^30))
  rw [q]
  exact Budgets.quotient m ((Random.bits_mul_le ..).trans ((Nat.add_le_add p.1 y.num).trans h))
    ((Random.bits_mul_le ..).trans ((Nat.add_le_add p.2.1 y.den).trans h))

private theorem rank_words {a : Input} {d : GridData a.n} {c : Vec a.n}
    {r : Reduction} {rank : ℕ} (node : NodeAt r a d 0 c) (small : rank < proposalModulus d) :
    bits (rank : ℤ) ≤ MeasuredSampling.bitsBound a ∧ bits (((2*halfSide d).toNat : ℕ) : ℤ) ≤ MeasuredSampling.bitsBound a ∧
      bits (halfSide d) ≤ MeasuredSampling.bitsBound a := by
  have q : (2*halfSide d).toNat ≤ proposalModulus d := by
    unfold proposalModulus
    exact Nat.le_self_pow (Nat.ne_of_gt a.valid.1) _
  have lo := SamplerCache.half_nonneg node
  have safe : (2*halfSide d).natAbs ≤ proposalModulus d := by omega
  have half : (halfSide d).natAbs ≤ (2*halfSide d).natAbs := by omega
  have modW := MeasuredSampling.rankBits node
  exact ⟨(cast_bits_le small.le).trans modW,(cast_bits_le q).trans modW,(cast_bits_le (half.trans safe)).trans modW⟩

private theorem fromInput (a : Input) : MeasuredInput.amount a ≤ MeasuredSampling.bitsBound a :=
  (MeasuredInput.bound a).trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.positive (by decide : 94 ≤ 95)))

private theorem inverse_narrow {a : Input} {d : GridData a.n} {c : Vec a.n}
    {r : Reduction} (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (word : (Request.leaf d c : Request a .leaf).widthOK)
    (w : Window) (fit : stdWidth a ≤ w.width)
    (i j : Fin a.n) :
    Rational.Width (rationalInverse d.gamma.basis i j)
      (2*MeasuredInverse.determinantBits a.n (MeasuredInverse.wordBudget a)+1+6*digitBits a+3) := by
  let W := MeasuredInverse.determinantBits a.n (MeasuredInverse.wordBudget a)
  let B := 2*W+1+6*digitBits a+3
  let A := d.gamma.basis
  have iv := MeasuredInverse.narrowed (w := w) node spec word fit
  have x : bits (denominator A : ℤ) ≤ W := iv.den
  have y : bits (Inverse.replaced A i j).det ≤ W := iv.cofactor i j
  have z : bits (integers A).det ≤ W := iv.original
  have n := Random.bits_mul_le (denominator A : ℤ) (Inverse.replaced A i j).det
  have p : 1 ≤ B := by unfold B; omega
  have nn : bits ((denominator A : ℤ)*(Inverse.replaced A i j).det) ≤ B := n.trans (by unfold B; omega)
  have zz : bits (integers A).det ≤ B := z.trans (by unfold B; omega)
  rw [← Inverse.ratio]
  exact Budgets.quotient p nn zz

private theorem env_mono (n p q : ℕ) (le : p ≤ q) :
    4*(p+Rows.dotBits n p)+4 ≤ 4*(q+Rows.dotBits n q)+4 := by
  unfold Rows.dotBits
  gcongr

def budget {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {r : Reduction} {rank : ℕ}
    (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (word : (Request.leaf d c : Request a .leaf).widthOK)
    (args : SamplerCache.Widths a d) (fit : stdWidth a ≤ w.width) (small : rank < proposalModulus d) :
    ProposalGeometry.Budget d c rank w := by
  let B := digitBits a
  let I := inverseBits a
  let F := forwardBits a
  have rankW := (cast_bits_le small.le).trans args.modulus
  let coarse := Budgets.geometry fit word rankW args.radix args.half args.radius
  obtain ⟨rankM,rad,half⟩ := rank_words node small
  have width := fromInput a
  have cc (i : Fin a.n) : Rational.Width (c i) B :=
    monotone (coarse.digits.offset i) (Budgets.widen (MeasuredInput.centers spec node i) width)
  have δ : Rational.Width d.delta B :=
    monotone args.delta (Budgets.widen (MeasuredDraw.scalars node).2 width)
  have rr : Rational.Width (Leaf.radius d) B := monotone args.radius (radius_width node)
  obtain ⟨dToI,iToF,map⟩ := increments a
  have bToI : B ≤ I := (show B ≤ 6*B+3 by omega).trans dToI
  have both : B ≤ min I F := le_min bToI (bToI.trans iToF)
  have v : I ≤ Budgets.invBits a := min_le_left ..
  have wi (i j : Fin a.n) : Rational.Width (rationalInverse d.gamma.basis i j) I :=
    monotone (coarse.inverse i j) (inverse_narrow node spec word w fit i j)
  have da (i j : Fin a.n) : Rational.Width (d.gamma.basis i j) B :=
    monotone (Budgets.widen (InverseBounds.raw_words word i j) (Budgets.payload_le a))
      (Budgets.widen (MeasuredInput.basis spec node i j) width)
  have pos : 0 < B :=
    lt_min coarse.positive (Nat.mul_pos (by decide) (pow_pos a.positive _))
  refine ⟨B,I,F,pos,⟨le_min rankW rankM,le_min args.radix rad,le_min args.half half,δ,cc⟩,
    dToI,Nat.le_add_left _ _,wi,fun i j => Budgets.widen (da i j) (bToI.trans iToF),
    fun i => Budgets.widen (cc i) both,Budgets.widen rr both,?_,?_⟩
  · exact (env_mono a.n _ _ v).trans coarse.inverseFit
  · exact (env_mono a.n _ _ map).trans coarse.forwardFit

end LinftySVP.Layered.Main.Impl.Leaf.GeometryTariff
