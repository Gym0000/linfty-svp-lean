import LinftySVP.Layered.Impl.Leaf.ProposalGeometry
import LinftySVP.Layered.Impl.Leaf.SamplingSetup
import LinftySVP.Layered.Impl.Leaf.InverseBounds

/-! Widths for the actual rational coordinates, inverse rows and samplers. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Budgets

open Algorithm Structured Model Kit ReduceBasis Parameters Prime.Prepare Pilot
open private SamplingSetup.bounds SamplingSetup.bound_width SamplingSetup.threshold_width
  from LinftySVP.Layered.Impl.Leaf.SamplingSetup
open private InverseBounds.raw_words from LinftySVP.Layered.Impl.Leaf.InverseBounds

abbrev B := SamplingSetup.bound
def X (a : Input) := a.n+a.S+payloadBits a+2
def invBits (a : Input) := (2*InverseBounds.determinantBits a+1)+(6*B a+3)
def projBits (a : Input) := invBits a+Rows.dotBits a.n (invBits a)

theorem widen {x : ℚ} {B K : ℕ} (width : Rational.Width x B) (h : B ≤ K) :
    Rational.Width x K := ⟨width.num.trans h,width.den.trans h⟩

theorem quotient {p q : ℤ} {K : ℕ} (one : 1 ≤ K)
    (num : bits p ≤ K) (den : bits q ≤ K) :
    Rational.Width ((p : ℚ)/q) K := by
  rcases lt_trichotomy 0 q with positive | rfl | negative
  · exact ⟨(Implementation.FractionNormalize.canonical_width _ _ positive K num den).1,
      (Implementation.FractionNormalize.canonical_width _ _ positive K num den).2⟩
  · simp only [Int.cast_zero,div_zero]
    exact ⟨by change 0 ≤ _; omega,by change 1 ≤ _; omega⟩
  · have w (v : ℤ) : bits (-v) = bits v := by simp [bits,FasterSVP.RAM.bits]
    have h := Implementation.FractionNormalize.canonical_width (-p) (-q) (by omega) K
      ((w p).symm ▸ num) ((w q).symm ▸ den)
    simpa only [Int.cast_neg,neg_div_neg_eq] using (show Rational.Width ((↑(-p):ℚ)/↑(-q)) K from ⟨h.1,h.2⟩)

theorem basic (a : Input) : 100*X a^3 = B a := rfl

theorem payload_le (a : Input) : payloadBits a ≤ B a := by
  let x := X a
  have h : payloadBits a ≤ x := by unfold x X; omega
  have hb := Nat.le_self_pow (by decide : 3 ≠ 0) x
  change payloadBits a ≤ 100*x^3
  omega

theorem proposal_inputs {r a w d c m} (ready : InputScalars.Ready a w d c m)
    (node : NodeAt r a d 0 c) :
    CountWidths a.n (B a) ∧ bits (proposalModulus d : ℤ) ≤ B a ∧
      bits ((2*halfSide d).toNat : ℤ) ≤ B a ∧ bits (halfSide d) ≤ B a ∧
      Rational.Width (Leaf.radius d) (B a) ∧ Rational.Width (retention d) (2*B a+2) := by
  obtain ⟨count,mod⟩ := SamplingSetup.bounds ready
  let x := X a
  have lo : 2 ≤ x := by unfold x X; omega
  have x2 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have x3 : 8 ≤ x^3 := Nat.pow_le_pow_left lo 3
  have bnd := InputScalars.bound_le a
  have hX : payloadBits a+2 ≤ x := by unfold x X; omega
  have raw := ready.centerWidth
  have tw : bits (2*halfSide d) ≤ 7*InputScalars.bound a+10 :=
    (Random.bits_mul_le ..).trans (by have h : bits (2:ℤ) = 2 := rfl; omega)
  have radix := (cast_bits_le (show (2*halfSide d).toNat ≤ (2*halfSide d).natAbs by omega)).trans tw
  have cnt : bits (⌈proposals d⌉₊ : ℤ) ≤ B a :=
    (cast_bits_le (count_lt_listCap node).le).trans
      (((Implementation.ClosureThreshold.Lmax_width a.n a.S).trans (SamplingSetup.threshold_width a)).trans (payload_le a))
  have den := Random.bits_mul_le (countDen a.n (treeDepth a.n) : ℤ) (⌈proposals d⌉₊ : ℤ)
  have ret : Rational.Width (retention d) (2*B a+2) := by
    rw [retention_ratio d a.valid.1 (mesh_positive node).1,Nat.cast_mul]
    have f : (↑(countDen a.n (treeDepth a.n)) : ℚ)*↑⌈proposals d⌉₊ =
        (((countDen a.n (treeDepth a.n) : ℤ)*(⌈proposals d⌉₊ : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [f,← Int.cast_natCast]
    have n0 : bits (countNum a.n (treeDepth a.n) : ℤ) ≤ B a := count.countNumerator
    have d0 : bits (countDen a.n (treeDepth a.n) : ℤ) ≤ B a := count.countDenominator
    exact quotient (by omega) (n0.trans (by omega)) (den.trans ((Nat.add_le_add d0 cnt).trans (by omega)))
  refine ⟨count,mod,radix.trans ?_,raw.trans ?_,widen ready.radiusWidth ?_,ret⟩ <;>
    change _ ≤ 100*x^3 <;> omega

theorem center_words {a : Input} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    ∀ i, Rational.Width (c i) (payloadBits a) := by
  intro i
  have part (z : ℤ) (hz : z ∈ wordsQ (c i)) : bits z ≤ payloadBits a := by
    apply word
    apply List.mem_append_right
    exact List.mem_flatten.mpr ⟨wordsQ (c i),List.mem_ofFn.mpr ⟨i,rfl⟩,hz⟩
  exact ⟨part _ (by simp [wordsQ]),part _ (by simp [wordsQ])⟩

private theorem inverse_width {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) (fit : stdWidth a ≤ w.width) :
    ∀ i j, Rational.Width (rationalInverse d.gamma.basis i j) (invBits a) := by
  intro i j
  have h := (InverseBounds.ready word fit).1
  have nw := Random.bits_mul_le (denominator d.gamma.basis : ℤ)
    (Inverse.replaced d.gamma.basis i j).det
  have b := h.den
  have v := h.cofactor i j
  rw [← Inverse.ratio]
  exact quotient (by unfold invBits; omega)
    (nw.trans (by unfold invBits; omega)) (h.original.trans (by unfold invBits; omega))

private theorem inverse_small (a : Input) : invBits a ≤ 1000*X a^4 := by
  let x := X a
  have xp : 1 ≤ x := by unfold x X; omega
  have n : a.n ≤ x := by unfold x X; omega
  have p : payloadBits a ≤ x := by unfold x X; omega
  have n2 : a.n*a.n ≤ x^2 := by rw [pow_two]; exact Nat.mul_le_mul n n
  have np : a.n*payloadBits a ≤ x^2 := by rw [pow_two]; exact Nat.mul_le_mul n p
  have h := Nat.mul_le_mul n (Nat.add_le_add_left np 1)
  rw [show x*(1+x^2) = x+x^3 by ring] at h
  have x3 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have ep : InverseBounds.entryBits a ≤ 4*x^3 := by
    unfold InverseBounds.entryBits
    have one := Nat.one_le_pow 3 x xp
    omega
  have det := Nat.mul_le_mul n ep
  rw [show x*(4*x^3) = 4*x^4 by ring] at det
  have x2 := Nat.pow_le_pow_right xp (show 2 ≤ 4 by decide)
  have x4 := Nat.pow_le_pow_right xp (show 3 ≤ 4 by decide)
  have one := Nat.one_le_pow 4 x xp
  unfold invBits InverseBounds.determinantBits
  change _+(6*(100*x^3)+3) ≤ 1000*x^4
  omega

private theorem square_room (a : Input) : 40000*(a.n+1)^2 ≤ X a := by
  let y := a.n+a.S+2
  have y1 : 1 ≤ y := by unfold y; omega
  have ny : a.n+1 ≤ y := by unfold y; omega
  have h := Nat.mul_le_mul (by decide : 40000 ≤ 10^20)
    ((Nat.pow_le_pow_left ny 2).trans (Nat.pow_le_pow_right y1 (by decide : 2 ≤ 256)))
  have e : 10^20*y^256 ≤ payloadBits a := by unfold payloadBits; dsimp [y]; omega
  exact h.trans (e.trans (by unfold X; omega))

private theorem projections_fit {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    4*(projBits a+Rows.dotBits a.n (projBits a))+4 ≤ (w.env 0).width := by
  let x := X a
  let n := a.n
  let I := invBits a
  let F := projBits a
  have xp : 1 ≤ x := by unfold x X; omega
  have one : 1 ≤ x^4 := Nat.one_le_pow 4 x xp
  have scale (v : ℕ) : v+Rows.dotBits n v ≤ (n+1)*(3*v+2) := by
    unfold Rows.dotBits
    rw [Nat.add_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_left n (show 2*v+1 ≤ 3*v+2 by omega)
    omega
  have dot := scale F
  have b : 3*F+2 ≤ (n+1)*(9*I+8) := by
    calc
      _ ≤ 3*((n+1)*(3*I+2))+2 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (scale I)) 2
      _ = (n+1)*(9*I+6)+2 := by ring
      _ ≤ (n+1)*(9*I+6)+(n+1)*2 := Nat.add_le_add_left
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) _
      _ = _ := by ring
  have q := dot.trans (Nat.mul_le_mul_left (n+1) b)
  rw [← Nat.mul_assoc,← sq] at q
  have bound : 4*(F+Rows.dotBits n F)+4 ≤ (n+1)^2*(40000*x^4) := by
    have IL : I ≤ 1000*x^4 := inverse_small a
    have m4 := Nat.mul_le_mul_left 4 q
    rw [show 4*((n+1)^2*(9*I+8)) = (n+1)^2*(36*I+32) by ring] at m4
    have big : 36*I+36 ≤ 40000*x^4 := by omega
    have mul := Nat.mul_le_mul_left ((n+1)^2) big
    rw [show 36*I+36 = (36*I+32)+4 by omega,Nat.mul_add] at mul
    have h : 4 ≤ (n+1)^2*4 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have marked := Nat.mul_le_mul_right (x^4) (square_room a)
  change (40000*(n+1)^2)*(x^4) ≤ x*x^4 at marked
  rw [show (40000*(n+1)^2)*(x^4) = (n+1)^2*(40000*x^4) by ring,mul_comm x (x^4),← pow_succ] at marked
  have x5 := Nat.pow_le_pow_right xp (show 5 ≤ 6 by decide)
  change 100*x^6 ≤ w.width at fit
  change _ ≤ w.width+addressBits (max w.hi 0)+2
  have mark : (n+1)^2*(40000*x^4) ≤ x^5 := marked
  have m := bound.trans mark
  change 4*(F+Rows.dotBits n F)+4 ≤ _
  omega

def geometry {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {rank : ℕ}
    (fit : stdWidth a ≤ w.width) (word : (Request.leaf d c : Request a .leaf).widthOK)
    (rw : bits (rank : ℤ) ≤ B a) (radix : bits ((2*halfSide d).toNat : ℤ) ≤ B a)
    (half : bits (halfSide d) ≤ B a) (radius : Rational.Width (Leaf.radius d) (B a)) :
    ProposalGeometry.Budget d c rank w := by
  have I : B a ≤ invBits a := by unfold invBits; omega
  have J : invBits a ≤ projBits a := by unfold projBits; omega
  have O : B a ≤ min (invBits a) (projBits a) := le_min I (I.trans J)
  have grow := Nat.mul_le_mul_left 2 J
  have n := Nat.mul_le_mul_left a.n (Nat.add_le_add_right grow 1)
  have diff : Rows.dotBits a.n (invBits a) ≤ Rows.dotBits a.n (projBits a) :=
    Nat.add_le_add_left n 1
  have wide := projections_fit fit
  exact ⟨B a,invBits a,projBits a,by change 0 < 100*X a^3; unfold X; positivity,
    ⟨rw,radix,half,widen (InputScalars.delta_words word) (payload_le a),
      fun i => widen (center_words word i) (payload_le a)⟩,
    by unfold invBits; omega,by unfold projBits; omega,inverse_width word fit,
    fun i j => widen (InverseBounds.raw_words word i j) ((payload_le a).trans (I.trans J)),
    fun i => widen (center_words word i) ((payload_le a).trans O),widen radius O,by omega,wide⟩

end LinftySVP.Layered.Main.Impl.Leaf.Budgets
