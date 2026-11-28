import LinftySVP.Layered.Impl.Gamma.Scalar
import LinftySVP.Implementation.T23ComputedDepthMath

/-! The exact first reaching depth, computed by the integer comparison used
by the frozen depth test. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Depth
open Algorithm Structured Kit
open Implementation.T23ComputedDepth (left right valueWidth)

def needed (n : ℕ) := valueWidth n n + 50

def init : Ops :=
  [.const 90 19,.const 91 20,.const 92 0,
   .mul 93 5 5,.mul 96 93 5,.add 94 96 9,
   .mul 93 93 93,.mul 93 93 93,.add 98 5 9,.const 97 16,
   .mul 98 97 98,.mul 93 98 93,.sub 95 93 94]

def body : Ops :=
  [.mul 93 93 90,.mul 94 94 91,.add 92 92 9,.sub 95 93 94]

def loop : Text := .whilePos 95 (block body)
def code : Text := .seq (block init) loop
def writes : Finset ℕ := Finset.Icc 90 98 ∪ {ctl}

structure Cursor (n i : ℕ) (m : Memory) : Prop where
  one : m 9 = 1
  nineteen : m 90 = 19
  twenty : m 91 = 20
  index : m 92 = i
  lhs : m 93 = (left n i : ℤ)
  rhs : m 94 = (right n i : ℤ)
  gap : m 95 = (left n i : ℤ) - (right n i : ℤ)

private theorem hits {n i : ℕ} {m : Memory} (hn : 0 < n) (cur : Cursor n i m) :
    0 < m 95 ↔ i < computedDepth n := by
  rw [cur.gap,sub_pos,Int.ofNat_lt]
  exact (Implementation.T23ComputedDepth.before_iff n i hn).symm

private theorem bitIndex (n i : ℕ) (hi : i ≤ computedDepth n) :
    addressBits i ≤ valueWidth n n := (Nat.size_le_size hi).trans
      (Implementation.T23ComputedDepth.depth_width n n)

local macro "depth_eval" : tactic => `(tactic|
  simp [Scalar.checked, writesIn, evalBlock, Named.Op.lower, bank, Op.instruction, Op.writeAddress,
    Op.eval, memoryAddresses, operands, Finsupp.update_apply, writes,
    show ctl = 256 from rfl, *] <;> omega)

private theorem start {w : Window} {m : Memory} {n b : ℕ}
    (hn : 0 < n) (dim : m 5 = n) (one : m 9 = 1) (room : 256 < w.hi)
    (wordB : needed n ≤ b) (fits : b ≤ (w.env 0).width) :
    let u := evalBlock init m
    Charge.Steps w b (block init) m u 13 ∧ SameOutside writes m u ∧ Cursor n 0 u := by
  have dimBits : addressBits n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have nv : bits (n : ℤ) ≤ b := dimBits.trans (by unfold needed valueWidth at wordB; omega)
  have oneWord : bits (1 : ℤ) ≤ b := by change 1 ≤ b; unfold needed valueWidth at wordB; omega
  have c19 : bits (19 : ℤ) ≤ b := by change 5 ≤ b; unfold needed valueWidth at wordB; omega
  have c16 : bits (16 : ℤ) ≤ b := c19
  have c20 : bits (20 : ℤ) ≤ b := c19
  have power (j : ℕ) (hj : j ≤ 8) : bits ((n : ℤ)^j) ≤ b := by
    have hp := Implementation.T23ComputedDepth.power_bits (n : ℤ) n j dimBits
    have h := Nat.mul_le_mul_right n hj
    unfold needed valueWidth at wordB
    omega
  have t2 : bits ((n : ℤ)*n) ≤ b := by simpa [pow_two] using power 2 (by decide)
  have t3 : bits ((n : ℤ)*n*n) ≤ b := by simpa [pow_succ] using power 3 (by decide)
  have eq4 : (n : ℤ)*n*((n : ℤ)*n) = (n : ℤ)^4 := by ring
  have eq8 : (n : ℤ)^4*(n : ℤ)^4 = (n : ℤ)^8 := by ring
  have t4 : bits ((n : ℤ)^4) ≤ b := power 4 (by decide)
  have t8 : bits ((n : ℤ)^8) ≤ b := power 8 (by decide)
  have np := Random.bits_add_le (n : ℤ) 1 dimBits (show bits (1 : ℤ) ≤ n from hn)
  have np' := Random.bits_mul_le (16 : ℤ) ((n : ℤ)+1)
  have side := Implementation.T23ComputedDepth.value_width n n 0 dimBits (Nat.zero_le _)
  have lhs : (left n 0 : ℤ) = 16*((n : ℤ)+1)*(n : ℤ)^8 := by simp [left]; ring
  have rhs : (right n 0 : ℤ) = (n : ℤ)*n*n+1 := by simp [right,pow_succ]
  rw [lhs,rhs] at side
  have sideWidth : valueWidth n n ≤ b := by unfold needed at wordB; omega
  have wzero : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have safe : Scalar.checked w.hi b init m := by
    unfold init
    simp [Scalar.checked, Named.Op.lower, bank, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, dim, one, eq4, eq8, wzero, oneWord, c16,c19,c20,t2,t3,t4,t8]
    unfold needed valueWidth at wordB
    have a := side.1
    have b' := side.2
    rw [show bits (16 : ℤ) = 5 from rfl] at np'
    omega
  refine ⟨safe.block fits,evalBlock_frame (by (unfold init; depth_eval)),?_⟩
  constructor <;> simp [init,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,one,eq4,eq8,lhs,rhs]

private theorem step {w : Window} {m : Memory} {n i b : ℕ}
    (cur : Cursor n i m) (next : i+1 ≤ computedDepth n) (room : 256 < w.hi)
    (wordB : needed n ≤ b) (fits : b ≤ (w.env 0).width) :
    let u := evalBlock body m
    Charge.Steps w b (block body) m u 4 ∧ SameOutside writes m u ∧ Cursor n (i+1) u := by
  have dimBits : addressBits n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have W : valueWidth n n ≤ b := by unfold needed at wordB; omega
  have c19 : bits (19 : ℤ) ≤ b := by change 5 ≤ b; unfold needed valueWidth at wordB; omega
  have c20 : bits (20 : ℤ) ≤ b := c19
  have c1 : bits (1 : ℤ) ≤ b := by change 1 ≤ b; unfold needed valueWidth at wordB; omega
  have iw : addressBits i ≤ b := (bitIndex n i (by omega)).trans W
  have atI := Implementation.T23ComputedDepth.value_width n n i dimBits (by omega)
  have atJ := Implementation.T23ComputedDepth.value_width n n (i+1) dimBits next
  have lhs : (left n (i+1) : ℤ) = (left n i : ℤ)*19 := by
    simp [Implementation.T23ComputedDepth.left_succ]
  have rhs : (right n (i+1) : ℤ) = (right n i : ℤ)*20 := by
    simp [Implementation.T23ComputedDepth.right_succ]
  rw [lhs,rhs] at atJ
  have h93 := cur.lhs
  have h94 := cur.rhs
  have h92 := cur.index
  have h19 := cur.nineteen
  have h20 := cur.twenty
  have h9 := cur.one
  have safe : Scalar.checked w.hi b body m := by
    unfold body
    simp [Scalar.checked,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,h93,h94,h92,h19,h20,h9,c1,c19,c20,iw]
    have wL : addressBits (left n i) ≤ b := atI.1.trans W
    have wR : addressBits (right n i) ≤ b := atI.2.trans W
    have wL' := atJ.1.trans W
    have wR' := atJ.2.trans W
    omega
  exact ⟨safe.block fits,evalBlock_frame (by (unfold body; depth_eval)),by
    constructor <;> simp [body,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h93,h94,h92,h19,h20,h9,lhs,rhs]⟩

private theorem iterate {w : Window} {n b : ℕ} (hn : 0 < n) (room : 256 < w.hi)
    (wordB : needed n ≤ b) (fits : b ≤ (w.env 0).width) :
    ∀ left i, i+left = computedDepth n → ∀ m, Cursor n i m →
      ∃ u, Charge.Steps w b loop m u (7*left+3) ∧
        SameOutside writes m u ∧ u 92 = computedDepth n := by
  have own : ctl ∈ writes := by simp [writes]
  intro left
  induction left with
  | zero =>
    intro i eq m cur
    have e : i = computedDepth n := by omega
    subst i
    have off : ¬0 < m 95 := fun hp => (Nat.lt_irrefl _) ((hits hn cur).mp hp)
    have d : addressBits n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have side := Implementation.T23ComputedDepth.value_width n n _ d le_rfl
    have fw := Random.bits_sub_le _ _ side.1 side.2
    have width : bits (m 95) ≤ (w.env 0).width := by
      rw [cur.gap]
      exact fw.trans ((show valueWidth n n+1 ≤ b by unfold needed at wordB; omega).trans fits)
    exact ⟨_,Charge.Steps.whileDone off room width,(SameOutside.refl _ _).update own 1,
      by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using cur.index⟩
  | succ left ih =>
    intro i eq m cur
    obtain ⟨advance, same, next⟩ := step cur (by omega) room wordB fits
    let u := (evalBlock body m).update ctl 1
    have cur' : Cursor n (i+1) u := by
      obtain ⟨e0,e1,e2,e3,e4,e5,e6⟩ := next
      constructor <;> simp_all only [u,Finsupp.update_apply,show ctl = 256 from rfl,
        Nat.reduceEqDiff,ite_false]
    obtain ⟨v,rest,frame,out⟩ := ih (i+1) (by omega) u cur'
    have d : addressBits n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have side := Implementation.T23ComputedDepth.value_width n n i d (by omega)
    have word : bits (m 95) ≤ (w.env 0).width := by
      rw [cur.gap]
      exact (Random.bits_sub_le _ _ side.1 side.2).trans
        ((show valueWidth n n+1 ≤ b by unfold needed at wordB; omega).trans fits)
    refine ⟨v,?_,(same.update own 1).trans frame,out⟩
    rw [show 7*(left+1)+3 = 1+4+2+(7*left+3) by omega]
    exact Charge.Steps.whileMore ((hits hn cur).mpr (by omega)) room word advance rest

theorem run {w : Window} {m : Memory} {n b : ℕ}
    (hn : 0 < n) (dim : m 5 = n) (one : m 9 = 1) (room : 256 < w.hi)
    (wordB : needed n ≤ b) (fits : b ≤ (w.env 0).width) :
    ∃ u, Charge.Steps w b code m u (7*computedDepth n+16) ∧
      SameOutside writes m u ∧ u 92 = computedDepth n := by
  obtain ⟨first,keep,next⟩ := start hn dim one room wordB fits
  obtain ⟨u,rest,frame,out⟩ := iterate hn room wordB fits (computedDepth n) 0 (Nat.zero_add _) _ next
  refine ⟨u,?_,keep.trans frame,out⟩
  rw [show 7*computedDepth n+16 = 13+(7*computedDepth n+3) by omega]
  exact first.seq rest

end LinftySVP.Layered.Main.Impl.Gamma.Depth
