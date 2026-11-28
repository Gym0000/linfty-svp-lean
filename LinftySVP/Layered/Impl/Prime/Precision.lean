import LinftySVP.Layered.Impl.Prime.PowerCall
import LinftySVP.Layered.Impl.Prime.Log
import LinftySVP.Layered.Impl.Prime.Parameters

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def depthLeft (n j : ℕ) := 16*n^8*(n+1)*19^j
def depthRight (n j : ℕ) := (n^3+1)*20^j
def nodes (j : ℕ) := 2^(j+2)
private def advance : Ops := [.mul 81 81 83,.mul 82 82 84,.mul 80 80 4,.sub 85 81 82]
private def loopRegs : Finset ℕ := {80,81,82,85,256}
def precisionCells : Finset ℕ := powerCells ∪ logCells 8 ∪ {80,81,82,83,84,85}

def DepthFits (w : Window) (n : ℕ) : Prop :=
  (∀ j ≤ computedDepth n, ∀ v ∈ [depthLeft n j,depthRight n j,nodes j],
    bits (v : ℤ) ≤ (w.env 0).width) ∧
  ∀ v ∈ [n,n+1,n+2,n^8,n^8*16,n^3,(n+2)^10,((n+2)^10)*Q n],
    bits (v : ℤ) ≤ (w.env 0).width

private theorem difference {w : Window} (p q : ℕ) (hp : bits (p : ℤ) ≤ (w.env 0).width)
    (hq : bits (q : ℤ) ≤ (w.env 0).width) : bits ((p : ℤ)-q) ≤ (w.env 0).width := by
  rcases le_total q p with le|le
  · rw [← Nat.cast_sub le]; exact (cast_bits_le (Nat.sub_le ..)).trans hp
  · rw [← neg_sub (q:ℤ) p,← Nat.cast_sub le]; change (-(↑(q-p) : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_neg,Int.natAbs_natCast]; exact (cast_bits_le (Nat.sub_le ..)).trans hq

theorem depth_fits (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) : DepthFits w a.n := by
  let x := a.X
  let n := a.n
  let d := computedDepth n
  have dim : n+1 ≤ x := by dsimp [n,x,Input.X]; omega
  have pow6 : x ≤ x^6 := Nat.le_self_pow (by decide) x
  have one : 1 ≤ x^6 := Nat.one_le_pow _ _ a.positive
  have db : d ≤ 304*x^6 := (computedDepth_le_searchBound n).trans (Nat.mul_le_mul_left 304 (Nat.pow_le_pow_left dim 6))
  have raw : 10^7*x^6 ≤ (w.env 0).width := by
    have p : Implementation.ClosureThreshold.width a.n a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
    exact p.trans ((payload_fits_word a).trans (fit.trans (by simp [Window.env]; omega)))
  have mul (p q : ℕ) : (p*q).size ≤ p.size+q.size := Implementation.addressBits_mul_le p q
  have pow (p k : ℕ) : (p^k).size ≤ k*p.size+1 := Implementation.addressBits_pow_le p k
  have add (p q : ℕ) : (p+q).size ≤ p.size+q.size+1 := Implementation.MatrixParsing.addressBits_add_le p q
  have self (u : ℕ) : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  have n1 := self n; have n2 := self (n+1); have n3 := self (n+2)
  have p8 := pow n 8; have p3 := pow n 3; have p10 := pow (n+2) 10
  have factor := mul 16 (n^8); have factor' := mul (n^8) 16
  have inLeft := mul (16*n^8) (n+1)
  have inRight := add (n^3) 1
  have qlen : (Q n).size = d+3 := Nat.size_pow
  have hb := mul ((n+2)^10) (Q n)
  rw [show (16:ℕ).size = 5 by decide] at factor factor'
  rw [show (1:ℕ).size = 1 by decide] at inRight
  change DepthFits w n
  constructor
  · intro j hj v hv
    have l := mul (16*n^8*(n+1)) (19^j); have r := mul (n^3+1) (20^j)
    have p19 := pow 19 j; have p20 := pow 20 j
    rw [show (19:ℕ).size = 5 by decide] at p19
    rw [show (20:ℕ).size = 5 by decide] at p20
    have q : (nodes j).size = j+3 := Nat.size_pow
    change _ ≤ d at hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv; change v.size ≤ _
    rcases hv with eq|eq|eq <;> subst v <;> simp (config := {failIfUnchanged := false}) only [depthLeft,depthRight] at * <;> omega
  · intro v hv; change v.size ≤ _
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with eq|eq|eq|eq|eq|eq|eq|eq <;> subst v <;> omega

private structure Level (n j : ℕ) (m : Memory) : Prop where
  lo : m 81 = depthLeft n j
  hi : m 82 = depthRight n j
  q : m 80 = nodes j
  test : m 85 = (depthLeft n j : ℤ)-depthRight n j
  ratioLo : m 83 = 19
  ratioHi : m 84 = 20
  two : m 4 = 2

private def depthBody : Text := .whilePos 85 (block advance)

private theorem depth_loop {w : Window} (n j : ℕ) (m : Memory) (hn : 0 < n) (space : DepthFits w n)
    (room : 256 < w.hi) (hj : j ≤ computedDepth n) (st : Level n j m) :
    ∃ u, Steps w depthBody m u (7*(computedDepth n-j)+3) ∧ SameOutside loopRegs m u ∧
      u 80 = Q n := by
  let d := computedDepth n
  have lit (v : ℕ) (hv : v ≤ 256) : bits (v : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (hv.trans room.le)).trans (by simp [Window.env]; omega)
  have fit (j : ℕ) (hj : j ≤ d) := space.1 j hj
  induction left : d-j generalizing j m with
  | zero =>
    have eqn : j=d := by change j ≤ d at hj; omega
    have test : depthTest n d := Nat.find_spec _
    have le := (depth_iff hn).mpr test
    change depthLeft n d ≤ depthRight n d at le
    have off : ¬0 < m 85 := by rw [st.test,eqn]; omega
    have W := difference (depthLeft n j) (depthRight n j) (fit j hj _ (by simp)) (fit j hj _ (by simp))
    have exit := Steps.whileDone (w := w) (r := (85:Reg)) (m := m) (body := block advance) off room (st.test ▸ W)
    exact ⟨_,by simpa [depthBody] using exit,(SameOutside.refl loopRegs m).update (a := ctl) (by decide) 1,
      by simpa [show ctl = 256 from rfl,Finsupp.update_apply,eqn,nodes,Q,d] using st.q⟩
  | succ left ih =>
    have lt : j < d := by omega
    have prior : ¬depthTest n j := Nat.find_min _ lt
    have gt : depthRight n j < depthLeft n j := lt_of_not_ge (fun h => prior ((depth_iff hn).mp h))
    have wl := fit j hj (depthLeft n j) (by simp); have wr := fit j hj (depthRight n j) (by simp)
    have wl' := fit (j+1) lt (depthLeft n (j+1)) (by simp)
    have wr' := fit (j+1) lt (depthRight n (j+1)) (by simp)
    have leftEq : depthLeft n (j+1) = depthLeft n j*19 := by simp [depthLeft,pow_succ,Nat.mul_assoc]
    have rightEq : depthRight n (j+1) = depthRight n j*20 := by simp [depthRight,pow_succ,Nat.mul_assoc]
    have qEq : nodes (j+1) = nodes j*2 := by change 2^((j+2)+1) = _; rw [pow_succ]; rfl
    have wwL : addressBits (depthLeft n j) ≤ _ := wl
    have wwR : addressBits (depthRight n j) ≤ _ := wr
    have wwQ : addressBits (nodes j) ≤ _ := fit j hj (nodes j) (by simp)
    rw [leftEq] at wl'; rw [rightEq] at wr'
    have mulL : bits ((depthLeft n j : ℤ)*19) ≤ _ := wl'
    have mulR : bits ((depthRight n j : ℤ)*20) ≤ _ := wr'
    have w19 : bits (19:ℤ) ≤ _ := lit 19 (by decide)
    have w20 : bits (20:ℤ) ≤ _ := lit 20 (by decide)
    have w2 : bits (2:ℤ) ≤ _ := lit 2 (by decide)
    let u := evalBlock advance m
    have safe : safeBlock w advance m := by
      simp [advance,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
        Finsupp.update_apply,st.lo,st.hi,st.q,st.ratioLo,st.ratioHi,st.two,wwL,wwR,wwQ,w19,w20,w2,mulL,mulR]; omega
    let z := u.update ctl 1
    have frame : SameOutside loopRegs m z := (evalBlock_frame (ops := advance)
      (by simp [advance,writesIn,loopRegs,Named.Op.lower,bank,Op.writeAddress])).update (a := ctl) (by decide) 1
    have cur : Level n (j+1) z := by
      constructor <;> simp [z,u,advance,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        show ctl = 256 from rfl,st.lo,st.hi,st.q,st.ratioLo,st.ratioHi,st.two,leftEq,rightEq,qEq]
    obtain ⟨v,rest,keep,out⟩ := ih (j+1) z lt cur (by omega)
    have W := difference (depthLeft n j) (depthRight n j) wl wr
    have pos : 0 < m 85 := by rw [st.test]; omega
    have go := Steps.whileMore (r := (85:Reg)) (m := m) pos room (st.test ▸ W) (Steps.block _ safe) rest
    exact ⟨v,by change Steps w (.whilePos 85 (block advance)) m v _; convert go using 1; simp [advance]; omega,
      frame.trans keep,out⟩

private def leftInit : Ops := [.const 83 16,.mul 81 81 83,.add 83 6 3,.mul 81 81 83]
private def rightInit : Ops := [.add 82 82 3,.const 80 4,.const 83 19,.const 84 20,.sub 85 81 82]

private theorem left_init {w n} (space : DepthFits w n) (m : Memory) (room : 256 < w.hi)
    (power : m 81 = ((n^8 : ℕ) : ℤ)) (nn : m 6 = n) (one : m 3 = 1) :
    let u := evalBlock leftInit m
    Steps w (block leftInit) m u 4 ∧ SameOutside ({81,83}:Finset ℕ) m u ∧ u 81 = (depthLeft n 0 : ℕ) := by
  have w16 : bits (16:ℤ) ≤ (w.env 0).width := (cast_bits_le (by omega : 16 ≤ w.hi)).trans (by simp [Window.env]; omega)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have wp : bits ((n:ℤ)^8) ≤ _ := space.2 (n^8) (by simp)
  have wn : addressBits n ≤ _ := space.2 n (by simp)
  have wa : bits ((n:ℤ)+1) ≤ _ := space.2 (n+1) (by simp)
  have wb : bits ((n:ℤ)^8*16) ≤ _ := space.2 (n^8*16) (by simp)
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := leftInit) (by simp [leftInit,writesIn,Named.Op.lower,bank,
    Op.writeAddress]),?_⟩
  · simp [leftInit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,power,nn,one,w16,w1,wp,wn,wa,wb]; omega
  · simp [leftInit,depthLeft,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,power,nn,one]; ring_nf; simp

private theorem right_init {w n} (space : DepthFits w n) (m : Memory) (room : 256 < w.hi)
    (lo : m 81 = depthLeft n 0) (high : m 82 = ((n^3 : ℕ) : ℤ)) (one : m 3 = 1) (two : m 4 = 2) :
    let u := evalBlock rightInit m
    Steps w (block rightInit) m u 5 ∧ SameOutside ({80,82,83,84,85}:Finset ℕ) m u ∧ Level n 0 u := by
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have literal (v : ℕ) (hv : v ≤ 256) : bits (v:ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (hv.trans room.le)).trans (by simp [Window.env]; omega)
  have w4 : bits (4:ℤ) ≤ _ := literal 4 (by decide)
  have w19 : bits (19:ℤ) ≤ _ := literal 19 (by decide)
  have w20 : bits (20:ℤ) ≤ _ := literal 20 (by decide)
  have wleft : addressBits (depthLeft n 0) ≤ _ := space.1 0 (Nat.zero_le _) (depthLeft n 0) (by simp)
  have wP : bits ((n:ℤ)^3) ≤ _ := space.2 (n^3) (by simp)
  have wSum : bits ((n:ℤ)^3+1) ≤ (w.env 0).width := by
    simpa [depthRight] using space.1 0 (Nat.zero_le _) (depthRight n 0) (by simp)
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := rightInit) (by simp [rightInit,writesIn,Named.Op.lower,bank,
    Op.writeAddress]),?_⟩
  · simp [rightInit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,high,lo,one,w4,w19,w20,w1,wP,wSum,wleft]; omega
  · constructor <;> simp [rightInit,nodes,depthRight,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,high,lo,one,two]

theorem precision_path {w : Window} (n : ℕ) (hn : 0 < n) (m : Memory) (room : 256 < w.hi)
    (space : DepthFits w n) (dim : m 6 = n) (zero : m 5 = 0) (one : m 3 = 1) (two : m 4 = 2) :
    ∃ u k, Steps w precision m u k ∧ k ≤ 7*computedDepth n+5*h n+160 ∧
      SameOutside precisionCells m u ∧ u 8 = h n ∧ u 80 = Q n := by
  have literal (v : ℕ) (hv : v ≤ 256) : bits (v:ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (hv.trans room.le)).trans (by simp [Window.env]; omega)
  have static {z} (f : SameOutside precisionCells m z) :
      z 6 = n ∧ z 5 = 0 ∧ z 3 = 1 ∧ z 4 = 2 :=
    ⟨(f _ (by decide)).trans dim,(f _ (by decide)).trans zero,(f _ (by decide)).trans one,(f _ (by decide)).trans two⟩
  have wn := space.2 n (by simp)
  obtain ⟨a,i,ra,bi,fa,av⟩ := powerCall_path (.reg 6) (.lit 8) 81 n 8 m room trivial hn zero two dim rfl wn
    (literal 8 (by decide)) (space.2 (n^8) (by simp))
  have fa' : SameOutside precisionCells m a := fa.mono (by decide)
  let b := evalBlock leftInit a
  obtain ⟨rb,fb,lb⟩ := left_init space a room av (static fa').1 (static fa').2.2.1
  have fb' : SameOutside precisionCells m b := fa'.trans (fb.mono (by decide))
  obtain ⟨c,j,rc,bj,fc,cv⟩ := powerCall_path (.reg 6) (.lit 3) 82 n 3 b room trivial hn (static fb').2.1
    (static fb').2.2.2 (static fb').1 rfl wn (literal 3 (by decide)) (space.2 (n^3) (by simp))
  have fc' : SameOutside precisionCells m c := fb'.trans (fc.mono (by decide))
  let d := evalBlock rightInit c
  obtain ⟨rd,fd,level⟩ := right_init space c room ((fc _ (by decide)).trans lb) cv
    (static fc').2.2.1 (static fc').2.2.2
  obtain ⟨e,loop,fe,Qe⟩ := depth_loop n 0 d hn space room (Nat.zero_le _) level
  have fe' : SameOutside precisionCells m e := (fc'.trans (fd.mono (by decide))).trans (fe.mono (by decide))
  let f := e.update 81 ((n+2 : ℕ) : ℤ)
  have wf := space.2 (n+2) (by simp)
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := literal 2 (by decide)
  have nw : addressBits n ≤ _ := wn
  have rf : Steps w (.atom (.add 81 6 4)) e f 1 := by
    simpa [f,Named.Op.lower,bank,Op.eval,(static fe').1,(static fe').2.2.2] using
      (Steps.atom (w := w) (m := e) (.add 81 6 4) (by intro x; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,(static fe').1,(static fe').2.2.2,nw,w2]; omega))
  have ff' : SameOutside precisionCells m f := fe'.update (a := 81) (by decide) _
  obtain ⟨g,k,rg,bk,fg,gv⟩ := powerCall_path (.reg 81) (.lit 10) 81 (n+2) 10 f room trivial (by omega)
    (static ff').2.1 (static ff').2.2.2 (by simp [Argument.value,f]) rfl wf (literal 10 (by decide))
    (space.2 ((n+2)^10) (by simp))
  have fg' : SameOutside precisionCells m g := ff'.trans (fg.mono (by decide))
  have Qg : g 80 = Q n := (fg 80 (by decide)).trans (by simpa [f,Finsupp.update_apply] using Qe)
  change g 81 = (((n+2)^10 : ℕ) : ℤ) at gv
  let t := g.update 81 (↑(((n+2)^10)*Q n : ℕ) : ℤ)
  have wQ : addressBits (Q n) ≤ _ := space.1 (computedDepth n) le_rfl (nodes _) (by simp)
  have wPow : bits (((n:ℤ)+2)^10) ≤ _ := space.2 ((n+2)^10) (by simp)
  have rt : Steps w (.atom (.mul 81 81 80)) g t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,gv,Qg] using
      (Steps.atom (w := w) (m := g) (.mul 81 81 80) (by intro x; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,gv,Qg,wQ,wPow]; omega))
  have ft : SameOutside precisionCells m t := fg'.update (a := 81) (by decide) _
  obtain ⟨u,y,last,by',fu,out⟩ := clog_path (81:Reg) (8:Reg) t _ (by
      dsimp [Q]; positivity : 0 < (n+2)^10*Q n) (by decide) (by decide) (by decide) room
    (static ft).2.1 (static ft).2.2.1 (static ft).2.2.2 (by change t 81 = _; simp [t])
    (space.2 _ (by simp))
  have qeq : Nat.clog 2 ((n+2)^10*Q n) = h n := by rw [Nat.mul_comm]; rfl
  rw [qeq] at out by'
  refine ⟨u,_,ra.seq (rb.seq (rc.seq (rd.seq (loop.seq (rf.seq (rg.seq (rt.seq (last.seq (Steps.skip w u))))))))),
    ?_,ft.trans (fu.mono (by decide)),out,(fu 80 (by decide)).trans (by simpa [t,Finsupp.update_apply] using Qg)⟩
  change i+(4+(j+(5+(7*(computedDepth n-0)+3+(1+(k+(1+(y+0)))))))) ≤ _
  rw [show (8:ℕ).size = 4 by decide] at bi
  rw [show (3:ℕ).size = 2 by decide] at bj
  rw [show (10:ℕ).size = 4 by decide] at bk
  simp only [Nat.sub_zero,Nat.add_zero] at *; omega

end LinftySVP.Layered.Main.Impl.Prime.Prepare
