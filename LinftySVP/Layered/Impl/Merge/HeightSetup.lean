import LinftySVP.Layered.Impl.Merge.Height

namespace LinftySVP.Layered.Main.Impl.Merge.Height
open Algorithm Structured Kit Model Constructors.Expressions

def writes : Finset ℕ := {83,84,85,86,87,88,89,213,ctl}
abbrev targetOps : Ops := [.mul 84 84 88,.const 89 1,.sub 85 84 89]

private theorem powWidth (a : Input) (j : ℕ) (le : j ≤ 5) : (a.n^j).size ≤ Scalar.base a := by
  have bit := Implementation.addressBits_pow_le a.n j
  have n : addressBits a.n ≤ a.n := Implementation.MatrixParsing.addressBits_le_value _
  have p := Nat.mul_le_mul le n
  change addressBits (a.n^j) ≤ _
  unfold Scalar.base; omega

private theorem initialized {w : Window} (a : Input) (m : Memory) (dim : m 40 = a.n)
    (one : m 13 = 1) (two : m 14 = 2) (cube : m 83 = (a.n^3 : ℕ)) (fifth : m 84 = (a.n^5 : ℕ))
    (room : 256 < w.hi) (large : 2^10*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock startOps m
    Steps w (block startOps) m u 10 ∧ SameOutside ({84,85,86,87,88,89}:Finset ℕ) m u ∧
      DepthState a.n 0 u := by
  have h20 : 5 ≤ Scalar.base a := by have := Scalar.large a; unfold Scalar.base; omega
  have safe : safeBlock w startOps m := by
    apply Scalar.safe startOps m (Scalar.base a) (by simp [startOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by
        intro d z hz
        simp [startOps,Scalar.loweredOps,Named.Op.lower] at hz
        rcases hz with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact (by decide : _ ≤ 5).trans h20)
      _ room (Scalar.positive a) large
    intro n hn; rw [show Scalar.reads startOps = {40,13,83,84} by decide] at hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact dim ▸ Scalar.address_le_base a
    · rw [one]; change 1 ≤ Scalar.base a; omega
    · exact cube ▸ powWidth a 3 (by decide)
    · exact fifth ▸ powWidth a 5 (by decide)
  have frame : writesIn ({84,85,86,87,88,89}:Finset ℕ) startOps m := by simp [startOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  constructor <;> simp [startOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,one,two,cube,fifth,
    leftReg,rightReg,Implementation.T23ComputedDepth.left,Implementation.T23ComputedDepth.right,nodes] <;> ring

private theorem target {w : Window} (a : Input) (m : Memory)
    (q : m 88 = (Q a.n : ℕ)) (ten : m 84 = ((a.n+2)^10 : ℕ)) (two : m 14 = 2)
    (room : 256 < w.hi) (large : 2^3*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock targetOps m
    Steps w (block targetOps) m u 3 ∧ SameOutside ({84,89,85}:Finset ℕ) m u ∧
      PrecisionState (Q a.n*(a.n+2)^10) 0 u := by
  have h := Implementation.ClosureThreshold.widths a.n a.S
  have reserve := Scalar.threshold a
  have t : ((a.n+2)^10).size ≤ Scalar.base a := by
    have upper := Nat.le_mul_of_pos_left ((a.n+2)^10) (Q_pos a.n)
    have bw := Nat.size_le_size (upper.trans (parameter_le_two_pow_h a.n))
    rw [Nat.size_pow] at bw
    have := h.heightValue; omega
  have safe : safeBlock w targetOps m := by
    apply Scalar.safe targetOps m (Scalar.base a)
      (by simp [targetOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [targetOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower]; exact Scalar.positive a)
      _ room (Scalar.positive a) large
    intro i hi; rw [show Scalar.reads targetOps = {88,84} by decide] at hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · exact q ▸ h.nodes.trans (by omega)
    · obtain rfl := Finset.mem_singleton.mp h'; exact ten ▸ t
  have f : writesIn ({84,89,85}:Finset ℕ) targetOps m := by simp [targetOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_⟩
  constructor <;> simp [targetOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,q,ten,two,mul_comm]

theorem steps {w : Window} (a : Input) (m : Memory) {lev xs} (sz : sized w a lev xs)
    (dim : m 40 = a.n) (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (room : 256 < w.hi) :
    ∃ z k, Steps w Machine.height m z k ∧ k ≤ 7*computedDepth a.n+5*h a.n+62 ∧
      SameOutside writes m z ∧ z 88 = (Q a.n : ℕ) ∧ z 89 = (2^h a.n : ℕ) := by
  have width : Scalar.base a ≤ (w.env 0).width := by simpa using Scalar.room a sz (n := 0) (by decide)
  obtain ⟨u,i,p,ic,fi,cube⟩ := Powers.literal (w := w) 83 40 3 a.n (by decide) (by decide) dim zero room
    (fun j le => (powWidth a j (by omega)).trans width)
  obtain ⟨v,j,q,jc,fj,fifth⟩ := Powers.literal (w := w) 84 40 5 a.n (by decide) (by decide)
    ((fi 40 (by decide)).trans dim) ((fi 12 (by decide)).trans zero) room (fun t le => (powWidth a t le).trans width)
  have before : SameOutside writes m v := (fi.mono (by decide)).trans (fj.mono (by decide))
  obtain ⟨prep,pf,st⟩ := initialized a v ((before 40 (by decide)).trans dim)
    ((before 13 (by decide)).trans one) ((before 14 (by decide)).trans two) ((fj 83 (by decide)).trans cube)
    fifth room (Scalar.room a sz (by decide))
  obtain ⟨t,k,depth,kc,df,nodes⟩ := depth_loop a st room (Scalar.room a sz (by decide))
  have f := (before.trans (pf.mono (by decide : {84,85,86,87,88,89} ⊆ writes))).trans (df.mono (by decide))
  let op : Ops := [.add 84 40 14]
  let x := evalBlock op t
  have wo : bits (2:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have dimT := (f 40 (by decide)).trans dim
  have twoT := (f 14 (by decide)).trans two
  have safe : safeBlock w op t := by simp [op,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
    memoryAddresses,operands,dimT,twoT,((Scalar.address_le_base a).trans width),wo]; omega
  have fx : SameOutside ({84}:Finset ℕ) t x := evalBlock_frame (ops := op)
    (by simp [op,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have base : x 84 = (a.n+2 : ℕ) := by simp [x,op,evalBlock,Named.Op.lower,bank,Op.eval,dimT,twoT]
  have ten (l : ℕ) (lt : l ≤ 10) : ((a.n+2)^l).size ≤ (w.env 0).width := by
    have up := Nat.pow_le_pow_right (by omega : 0 < a.n+2) lt
    have below := Nat.le_mul_of_pos_left ((a.n+2)^10) (Q_pos a.n)
    have bound := Nat.size_le_size (up.trans (below.trans (parameter_le_two_pow_h a.n)))
    rw [Nat.size_pow] at bound
    have := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
    have := Scalar.threshold a
    omega
  obtain ⟨y,l,raise,lc,fy,yv⟩ := Powers.literal (w := w) 84 84 10 (a.n+2) (by decide) (by decide) base
    ((fx 12 (by decide)).trans ((f 12 (by decide)).trans zero)) room ten
  have aux := (fx.mono (show {84} ⊆ writes by decide)).trans (fy.mono (show {84,213} ⊆ writes by decide))
  have keep := f.trans aux
  have yQ := (fy 88 (by decide)).trans ((fx 88 (by decide)).trans nodes)
  obtain ⟨set,g,state⟩ := target a y yQ yv ((keep 14 (by decide)).trans two) room (Scalar.room a sz (by decide))
  obtain ⟨z,b,endRun,bc,fr,out⟩ := precision_loop a state room (Scalar.room a sz (by decide))
  have path := p.seq (q.seq (prep.seq (depth.seq ((Steps.block _ safe).seq (raise.seq (set.seq (endRun.seq (Steps.skip w _))))))))
  refine ⟨_,_,path,?_,(keep.trans (g.mono (by decide))).trans (fr.mono (by decide)),
    (fr 88 (by decide)).trans ((g 88 (by decide)).trans yQ),out⟩
  change i+(j+(10+(k+(1+(l+(3+(b+0))))))) ≤ _; omega

end LinftySVP.Layered.Main.Impl.Merge.Height
