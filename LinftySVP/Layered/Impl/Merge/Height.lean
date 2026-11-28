import LinftySVP.Layered.Impl.Merge.Powers
import LinftySVP.Layered.Impl.Merge.SearchLoop
import LinftySVP.Implementation.T23ComputedDepthMath

/-! Two first-reaching comparisons. The first one returns the very Q from
the frozen rational depth test. The second doubles to the first power of two
above Q*(n+2)^10. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Height
open Algorithm Structured Kit Model Constructors.Expressions
open Implementation.T23ComputedDepth (left right before_iff left_succ right_succ)

abbrev depthOps : Ops := [.mul 84 84 86,.mul 85 85 87,.mul 88 88 14,.sub 89 84 85]
abbrev precisionOps : Ops := [.mul 89 89 14,.sub 85 84 89]
abbrev startOps : Ops := [.add 85 40 13,.mul 84 84 85,.mul 84 84 83,.const 86 16,.mul 84 84 86,
  .add 85 83 13,.const 86 19,.const 87 20,.const 88 4,.sub 89 84 85]
def leftReg (n i : ℕ) : ℤ := left n i
def rightReg (n i : ℕ) : ℤ := right n i
def nodes (i : ℕ) := 2^(i+2)

private theorem values (a : Input) (i : ℕ) (le : i ≤ computedDepth a.n) :
    bits (leftReg a.n i) ≤ Scalar.base a ∧ bits (rightReg a.n i) ≤ Scalar.base a ∧
      (nodes i).size ≤ Scalar.base a ∧ bits (leftReg a.n i - rightReg a.n i) ≤ Scalar.base a := by
  have step := Implementation.T23ComputedDepth.value_width a.n a.n.size i (le_refl _) le
  have small := Implementation.MatrixParsing.addressBits_le_value a.n
  change a.n.size ≤ a.n at small
  have dp : depthSearchBound a.n+1 ≤ payloadBits a := by
    have one : 0 < 4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B := by omega
    have bnd := Nat.le_mul_of_pos_right (depthSearchBound a.n+1) one
    unfold payloadBits meshBits; omega
  have large := Scalar.large a
  have res : Implementation.T23ComputedDepth.valueWidth a.n a.n.size + 1 ≤ Scalar.base a := by
    unfold Implementation.T23ComputedDepth.valueWidth Scalar.base; omega
  have q := (Implementation.ClosureThreshold.widths a.n a.S).nodes
  have node : nodes i ≤ Q a.n := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right le 2)
  have bc := Scalar.threshold a
  have gap := Random.bits_sub_le _ _ step.1 step.2
  exact ⟨step.1.trans (by omega),step.2.trans (by omega),(Nat.size_le_size node).trans (q.trans (by omega)),gap.trans res⟩

structure DepthState (n i : ℕ) (m : Memory) : Prop where
  left : m 84 = leftReg n i
  right : m 85 = rightReg n i
  small : m 86 = 19
  large : m 87 = 20
  nodes : m 88 = (Height.nodes i : ℕ)
  flag : m 89 = leftReg n i-rightReg n i
  two : m 14 = 2

private theorem depthBody {w : Window} (a : Input) (i : ℕ) (le : i < computedDepth a.n) (m : Memory)
    (st : DepthState a.n i m) (room : 256 < w.hi) (large : 2^4*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock depthOps m
    Steps w (block depthOps) m u 4 ∧ SameOutside ({84,85,88,89,ctl} : Finset ℕ) m u ∧
      DepthState a.n (i+1) (u.update ctl 1) := by
  let W := Scalar.base a
  have h := values a i le.le
  have W20 : 5 ≤ W := by have := Scalar.large a; dsimp [W,Scalar.base]; omega
  obtain ⟨l,r,s,b,q,f,t⟩ := st
  have safe : safeBlock w depthOps m := by
    apply Scalar.safe depthOps m W (by simp [depthOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [depthOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower])
      _ room (Scalar.positive a) large
    intro n hn
    rw [show Scalar.reads depthOps = {84,85,86,87,88,14} by decide] at hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · exact l ▸ h.1
    · exact r ▸ h.2.1
    · rw [s]; exact W20
    · rw [b]; exact W20
    · exact q ▸ h.2.2.1
    · rw [t]; change 2 ≤ W; omega
  have wr : writesIn ({84,85,88,89,ctl} : Finset ℕ) depthOps m := by simp [depthOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have leftNext : leftReg a.n (i+1) = leftReg a.n i*19 := by simp [leftReg,left_succ]
  have rightNext : rightReg a.n (i+1) = rightReg a.n i*20 := by simp [rightReg,right_succ]
  have next : nodes (i+1) = nodes i*2 := by change (2:ℕ)^((i+2)+1) = 2^(i+2)*2; exact pow_succ ..
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  constructor <;> simp [depthOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    show ctl = 256 from rfl,l,r,s,b,q,t,next,leftNext,rightNext]

theorem depth_loop {w : Window} {m : Memory} (a : Input) (st : DepthState a.n 0 m)
    (room : 256 < w.hi) (large : 2^4*Scalar.base a ≤ (w.env 0).width) :
    ∃ z k, Steps w (.whilePos 89 (block depthOps)) m z k ∧ k ≤ 7*computedDepth a.n+3 ∧
      SameOutside ({84,85,88,89,ctl}:Finset ℕ) m z ∧ z 88 = (Q a.n : ℕ) := by
  obtain ⟨z,k,run,kc,f,done⟩ := SearchLoop.increasing (w := w) 89 (block depthOps) _ 4 (computedDepth a.n)
    (DepthState a.n) room (by decide : ctl ∈ ({84,85,88,89,ctl} : Finset ℕ)) (by
      intro i le m h
      change (0 < m 89 ↔ i < computedDepth a.n) ∧ bits (m 89) ≤ (w.env 0).width
      rw [h.flag]
      refine ⟨?_,(values a i le).2.2.2.trans (by omega)⟩
      rw [before_iff _ _ a.valid.1]
      change 0 < (left a.n i : ℤ)-(right a.n i : ℤ) ↔ _
      omega) (by
      intro i hi m h
      obtain ⟨p,f,out⟩ := depthBody a i hi m h room large
      exact ⟨_,4,p,le_rfl,f,out⟩) (by
      intro m h
      obtain ⟨a,b,c,d,e,f,g⟩ := h
      constructor <;> simp [show ctl = 256 from rfl,Finsupp.update_apply,a,b,c,d,e,f,g]) m 0 (Nat.zero_le _) st
  exact ⟨_,_,run,by simpa using kc,f,done.nodes⟩

private theorem twoWords (a : Input) (i : ℕ) (lt : i ≤ h a.n) : (2^i).size ≤ Scalar.base a :=
  by rw [Nat.size_pow]; have := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
     have := Scalar.threshold a; omega

structure PrecisionState (T i : ℕ) (m : Memory) : Prop where
  target : m 84 = T
  power : m 89 = (2^i : ℕ)
  guard : m 85 = (T:ℤ)-(2^i : ℕ)
  two : m 14 = 2

theorem precision_loop {w : Window} {m : Memory} (a : Input)
    (st : PrecisionState (Q a.n*(a.n+2)^10) 0 m) (room : 256 < w.hi)
    (large : 2^4*Scalar.base a ≤ (w.env 0).width) :
    ∃ z k, Steps w (.whilePos 85 (block precisionOps)) m z k ∧ k ≤ 5*h a.n+3 ∧
      SameOutside ({85,89,ctl}:Finset ℕ) m z ∧ z 89 = (2^h a.n : ℕ) := by
  let T := Q a.n*(a.n+2)^10
  have H : (h a.n) = Nat.clog 2 T := rfl
  have wt : T.size ≤ Scalar.base a := (Nat.size_le_size (parameter_le_two_pow_h a.n)).trans (twoWords a _ le_rfl)
  have it (i : ℕ) (hi : i < h a.n) (u : Memory) (st : PrecisionState T i u) :
      let v := evalBlock precisionOps u
      Steps w (block precisionOps) u v 2 ∧ SameOutside ({85,89,ctl}:Finset ℕ) u v ∧
        PrecisionState T (i+1) (v.update ctl 1) := by
    obtain ⟨value,pow,test,two⟩ := st
    have H2 : 2 ≤ Scalar.base a := by unfold Scalar.base; omega
    have safe := Scalar.safe (w := w) precisionOps u (Scalar.base a)
      (by simp [precisionOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [precisionOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower]) (by
        intro j hj; rw [show Scalar.reads precisionOps = {84,89,14} by decide] at hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl|rfl
        · exact value ▸ wt
        · exact pow ▸ (twoWords a i hi.le)
        · exact two ▸ H2) room (Scalar.positive a) (by change 4*Scalar.base a ≤ _; omega)
    have f : writesIn ({85,89,ctl}:Finset ℕ) precisionOps u := by simp [precisionOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
    refine ⟨Steps.block _ safe,evalBlock_frame f,?_⟩
    constructor <;> simp [precisionOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
      value,pow,two,pow_succ]
  obtain ⟨z,k,p,kc,fr,done⟩ := SearchLoop.increasing (w := w) 85 (block precisionOps) _ 2 (h a.n)
    (PrecisionState T) room (by decide : ctl ∈ ({85,89,ctl}:Finset ℕ)) (by
      intro i hi m st; change (0 < m 85 ↔ i < h a.n) ∧ bits (m 85) ≤ (w.env 0).width; rw [st.guard]
      have wi : bits (↑(2^i:ℕ) : ℤ) ≤ Scalar.base a := twoWords a i hi
      have tw : bits (T:ℤ) ≤ Scalar.base a := wt
      have sw := Random.bits_sub_le _ _ tw wi
      refine ⟨?_,sw.trans (by have := Scalar.positive a; omega)⟩
      rw [H,Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega) (by
      intro i hi m st; obtain ⟨run,f,out⟩ := it i hi m st
      exact ⟨_,2,run,le_rfl,f,out⟩) (by
      rintro u ⟨target,pow,guard,two⟩
      constructor <;> simp [Finsupp.update_apply,show ctl=256 from rfl,target,pow,guard,two]) m 0 (Nat.zero_le _) st
  exact ⟨_,_,p,by simpa using kc,fr,done.power⟩

end LinftySVP.Layered.Main.Impl.Merge.Height
