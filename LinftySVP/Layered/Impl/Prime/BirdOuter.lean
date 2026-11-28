import LinftySVP.Layered.Impl.Prime.BirdRows

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
open Algorithm Structured Model Kit
open private rowTail from LinftySVP.Layered.Impl.Prime.BirdRows

private def startRows : Ops := [.const 70 0,.add 73 6 5]
private def swapBuffers : Ops := [.add 78 61 5,.add 61 62 5,.add 62 78 5,.sub 69 69 3]
private def pass : Text := sequence [block startRows,rows,block swapBuffers]
def outerRegs : Finset ℕ := rowRegs ∪ {61,62,69}
def workSet {n w} (l : Layout w n) := outerRegs ∪ (cellRange l.f (n*n) ∪ cellRange l.g (n*n))
private theorem swapSet {w n} (l : Layout w n) : workSet l.swap = workSet l := by
  simp only [workSet,Layout.swap,Finset.union_comm (cellRange l.g (n*n))]

def passMax (n : ℕ) := 2+(n*(rowMax n+3)+3)+4

private theorem addrWidth {w : Window} (k : ℕ) (le : k ≤ w.hi) : bits (k : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le le).trans (by simp [Window.env]; omega)

private theorem one_pass {w n A F U M} {l : Layout w n} (s : Width l A F U M) (m : Memory)
    (st : Data l A F m) (j : ℕ) (left : m 69 = ((j+1 : ℕ) : ℤ)) (bound : j+1 ≤ n) :
    ∃ u k, Steps w pass m u k ∧ k ≤ passMax n ∧ SameOutside (workSet l) m u ∧
      Data l.swap A (nextValue n A F) u ∧ u 69 = j := by
  have lowA := l.lowA; have lowF := l.lowF; have lowG := l.lowG
  have topA := l.capA; have topF := l.capF; have topG := l.capG
  have room : 256 < w.hi := by omega
  have nTop : n ≤ w.hi := (Nat.le_mul_of_pos_right n (by omega : 0 < n)).trans (by omega)
  have wn : addressBits n ≤ _ := addrWidth (w := w) n nTop
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  let x := evalBlock startRows m
  have begin := Steps.block (w := w) (m := m) startRows (by
    simp [startRows,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,st.dim,st.zero,wn,w0]; omega)
  have kx : SameOutside ({70,73}:Finset ℕ) m x := evalBlock_frame (ops := startRows) (by
    simp [writesIn,startRows,Named.Op.lower,bank,Op.writeAddress])
  let dest := rowRegs ∪ cellRange l.g (n*n)
  have kx' : SameOutside dest m x := (kx.mono (by decide : ({70,73}:Finset ℕ) ⊆ rowRegs)).mono (Finset.subset_union_left ..)
  obtain ⟨v,k,body,kb,frame,done⟩ := rows_path s 0 x (st.keep kx') (Nat.zero_le _)
    (by simp [x,startRows,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (by simp [x,startRows,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,st.dim,st.zero])
  have shape : SameOutside dest x v := by simpa only [rowTail,Nat.zero_mul,Nat.add_zero,cellRange,dest] using frame
  have kv := kx'.trans shape
  have sv := st.keep kv
  have count : v 69 = ((j+1 : ℕ) : ℤ) := (kv 69 (by
    simp [dest,cellRange,rowRegs,innerRegs]; omega)).trans left
  have wf := addrWidth (w := w) l.f (by omega); have wg := addrWidth (w := w) l.g (by omega)
  have wj : bits ((j : ℤ)+1) ≤ _ := addrWidth (w := w) (j+1) (by omega)
  let u := evalBlock swapBuffers v
  have endRun := Steps.block (w := w) (m := v) swapBuffers (by
    have wf' : addressBits l.f ≤ _ := wf; have wg' : addressBits l.g ≤ _ := wg
    simp [swapBuffers,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,sv.f,sv.g,sv.one,sv.zero,wf',wg',w1,w0,count,wj]; omega)
  have ku : SameOutside ({61,62,69,78}:Finset ℕ) v u := evalBlock_frame (ops := swapBuffers) (by
    simp [writesIn,swapBuffers,Named.Op.lower,bank,Op.writeAddress])
  have sub : dest ⊆ workSet l := Finset.union_subset_union (by decide : rowRegs ⊆ outerRegs) (Finset.subset_union_right ..)
  have fr : SameOutside (workSet l) m u := (kv.mono sub).trans ((ku.mono
    (by decide : ({61,62,69,78}:Finset ℕ) ⊆ outerRegs)).mono (Finset.subset_union_left ..))
  have sw : Data l.swap A (nextValue n A F) u := by
    refine ⟨(ku _ (by decide)).trans sv.a,?_,?_,(ku _ (by decide)).trans sv.dim,
      (ku _ (by decide)).trans sv.one,(ku _ (by decide)).trans sv.zero,?_,?_⟩
    · simp [u,swapBuffers,Layout.swap,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sv.g,sv.zero]
    · simp [u,swapBuffers,Layout.swap,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sv.f,sv.zero]
    · intro i hi c hc; exact (ku _ (by change l.a+(i*n+c) ∉ _; simp; omega)).trans (sv.input i hi c hc)
    · intro i hi c hc; exact (ku _ (by change l.g+(i*n+c) ∉ _; simp; omega)).trans (done i (Nat.zero_le _) hi c hc)
  refine ⟨u,_,begin.seq (body.seq (endRun.seq (Steps.skip w u))),?_,fr,sw,?_⟩
  · change 2+(k+(4+0)) ≤ 2+(n*(rowMax n+3)+3)+4; rw [Nat.sub_zero] at kb; omega
  · simp [u,swapBuffers,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sv.one,count]

private theorem stage_width (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) (l : Layout w a.n)
    (t : ℕ) (ht : t ≤ a.n) : Width l (BirdDet.get a.n (table a)) (valuesAt a t) (unit a) (bound a t) := by
  have base : 1 ≤ unit a := Nat.one_le_pow _ _ (by decide)
  have grow : 0 < growth a := by dsimp [growth,unit]; positivity
  have mult : 2*a.n*(bound a t*unit a) ≤ bound a (t+1) := by
    calc _ ≤ 2*(a.n+1)*(bound a t*unit a) := by gcongr; omega
         _ = _ := by simp only [bound,growth,pow_succ]; ring
  exact ⟨base,Nat.one_le_pow _ _ grow,matrix_bound a,iter_bound a t,(cast_bits_le mult).trans (bound_word a fit ht)⟩

private theorem iter {w} (a : Input) (width : stdWidth a ≤ w.width) (remaining t : ℕ) (l : Layout w a.n)
    (m : Memory) (st : Data l (BirdDet.get a.n (table a)) (valuesAt a t) m) (left : m 69 = remaining)
    (budget : t+remaining = a.n-1) :
    ∃ u k, ∃ l' : Layout w a.n, Steps w (.whilePos 69 pass) m u k ∧ k ≤ remaining*(passMax a.n+3)+3 ∧
      SameOutside (workSet l) m u ∧ workSet l' = workSet l ∧
      Data l' (BirdDet.get a.n (table a)) (valuesAt a (a.n-1)) u := by
  have npos := a.valid.1
  have room : ctl < w.hi := by change 256 < _; have := l.lowA; have := l.capA; omega
  induction remaining generalizing t m l with
  | zero =>
    have time := Steps.whileDone (w := w) (r := (69:Reg)) (m := m) (body := pass) (by change ¬0 < m 69; omega) room
      (left ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    have keep : SameOutside (rowRegs ∪ cellRange l.g (a.n*a.n)) m (m.update ctl 1) :=
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1
    have eqn : t = a.n-1 := by omega
    exact ⟨_,3,l,time,by simp,(SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs)) 1,
      rfl,eqn ▸ (st.keep keep)⟩
  | succ j ih =>
    have s := stage_width a width l t (by omega)
    obtain ⟨v,k,body,bound,fr,sw,lv⟩ := one_pass s m st j left (by omega)
    let z := v.update ctl 1
    have keep : SameOutside (workSet l) m z := fr.update (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs)) 1
    have transfer : SameOutside (rowRegs ∪ cellRange l.swap.g (a.n*a.n)) v z :=
      (SameOutside.refl _ v).update (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1
    have eqn : valuesAt a (t+1) = nextValue a.n (BirdDet.get a.n (table a)) (valuesAt a t) := by
      funext i j; simp [valuesAt,Function.iterate_succ_apply',nextValue,BirdDet.stepEntry_eq]
    have nRoom : a.n ≤ w.hi := (Nat.le_mul_of_pos_right a.n npos).trans (by have := l.capA; omega)
    obtain ⟨u,q,l',rest,bq,fs,e,post⟩ := ih (t+1) l.swap z (eqn ▸ sw.keep transfer)
      (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using lv) (by omega)
    have guard := left ▸ addrWidth (w := w) (j+1) (by omega)
    have path := Steps.whileMore (r := (69:Reg)) (m := m) (by change 0 < m 69; omega) room guard body rest
    refine ⟨u,_,l',path,by rw [Nat.succ_mul]; omega,keep.trans ((swapSet l) ▸ fs),e.trans (swapSet l),post⟩

private def buffers (a : Input) (w : Window) (cap : matrixBase a w+3*(a.n*a.n) ≤ w.hi) : Layout w a.n := by
  let A := matrixBase a w
  let N := a.n*a.n
  have lo := w.above
  have alow : 257 < A := by dsimp [A,matrixBase]; omega
  exact ⟨A,A+N,A+2*N,alow,by omega,by omega,by change A+N ≤ _; omega,by change A+N+N ≤ _; omega,
    by change A+2*N+N ≤ _; omega,range_disjoint (by omega),range_disjoint (by omega),range_disjoint (by omega)⟩

def detSteps (n : ℕ) := 1+((n-1)*(passMax n+3)+3)+1+4

/-- All n-1 Bird iterations, the actual front-buffer reload, and the sign
normalization that returns |det(A)| in register 63. -/
theorem determinant_path (a : Input) (ell : ℚ) (w : Window) (m : Memory) (mb : MatrixBank a ell w m)
    (cap : matrixBase a w+3*(a.n*a.n) ≤ w.hi) (width : stdWidth a ≤ w.width) :
    ∃ u k, Steps w determinant m u k ∧ k ≤ detSteps a.n ∧
      SameOutside (insert 63 (workSet (buffers a w cap))) m u ∧ u 63 = (↑(integers a.B).det.natAbs : ℤ) := by
  let l := buffers a w cap
  have npos := a.valid.1
  have room : 256 < w.hi := by have := w.above; dsimp [matrixBase] at cap; omega
  have nroom : a.n ≤ w.hi := (Nat.le_mul_of_pos_right a.n npos).trans (by dsimp [matrixBase] at cap; omega)
  have read {p} (raw : readWordsAt m p (matrixWords a)) : MatrixData a.n p (BirdDet.get a.n (table a)) m := by
    intro i hi j hj
    have ix := offset_lt hi hj
    have len : (matrixWords a).length = a.n*a.n := by simp [matrixWords,entries_length]
    have val := raw (i*a.n+j) (by omega)
    change _ = (table a).getD (a.n*i+j) 0
    simpa [table,Array.getD,Nat.mul_comm a.n i,show i*a.n+j < (matrixWords a).length by omega] using val
  have st : Data l (BirdDet.get a.n (table a)) (valuesAt a 0) m :=
    ⟨mb.A,mb.F,mb.G,mb.dim,mb.one,mb.zero,read mb.matrix,read mb.working⟩
  let x := m.update 69 ((a.n : ℤ)-1)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWidth (w := w) 1 (by omega)
  have wn : addressBits a.n ≤ _ := addrWidth (w := w) a.n nroom
  have start : Steps w (.atom (.sub 69 6 3)) m x 1 := by
    simpa [x,Op.eval,Named.Op.lower,bank,mb.dim,mb.one] using
      (Steps.atom (w := w) (m := m) (.sub 69 6 3) (by intro d; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,mb.dim,mb.one,wn,w1]; omega))
  have fixed : SameOutside (workSet l) m x := (SameOutside.refl _ _).update (a := 69)
    (Finset.mem_union_left _ (by decide : 69 ∈ outerRegs)) _
  have xData : Data l (BirdDet.get a.n (table a)) (valuesAt a 0) x := by
    obtain ⟨aa,ff,gg,nn,one,zero,input,previous⟩ := st
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (solve | simp [x,Finsupp.update_apply, *]) | skip
    · intro i hi j hj
      simp [x,Finsupp.update_apply,show l.a+(i*a.n+j) ≠ 69 by have := l.lowA; omega,input i hi j hj]
    · intro i hi j hj
      simp [x,Finsupp.update_apply,show l.f+(i*a.n+j) ≠ 69 by have := l.lowF; omega,previous i hi j hj]
  obtain ⟨v,j,l',loop,cost,fr,_,next⟩ := iter a width (a.n-1) 0 l x xData (by simp [x]; omega) (by omega)
  have fv : SameOutside (workSet l) m v := fixed.trans fr
  let val := valuesAt a (a.n-1) 0 0
  have atF : v l'.f = val := by simpa [val] using next.previous 0 npos 0 npos
  have wd : bits val ≤ (w.env 0).width := by
    have cap := iter_bound a (a.n-1) 0 npos 0 npos
    have mono : bound a (a.n-1) ≤ bound a (a.n-1+1) := by
      change (growth a)^(a.n-1+1) ≤ (growth a)^(a.n-1+1+1)
      exact Nat.pow_le_pow_right (by dsimp [growth,unit]; positivity) (by omega)
    exact (cast_bits_le (cap.trans mono)).trans (bound_word a width (Nat.sub_le a.n 1))
  let z := v.update 63 val
  have low := l'.lowF
  have inF : l'.f < w.hi := by have := l'.capF; have := Nat.mul_pos npos npos; omega
  have wf : addressBits l'.f ≤ _ := addrWidth l'.f inF.le
  have load : Steps w (.atom (.load 63 61)) v z 1 := by
    simpa [z,Op.eval,Named.Op.lower,bank,next.f,atF] using
      (Steps.atom (w := w) (m := v) (.load 63 61) (by intro d; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,next.f,atF,wf,wd]; omega))
  have kZ : SameOutside (insert 63 (workSet l)) m z := (fv.mono (Finset.subset_insert ..)).update (Finset.mem_insert_self ..) _
  have inp : z 63 = val := by simp [z]
  have arm : ∃ u k, Steps w (.ifPos 63 .skip (.atom (.sub 63 5 63))) z u k ∧ k ≤ 4 ∧
      SameOutside (insert 63 (workSet l)) z u ∧ u 63 = (val.natAbs : ℤ) := by
    by_cases pos : 0 < val
    · exact ⟨z,1,Steps.ifTrue (r := (63:Reg)) (m := z) (by change 0 < z 63; omega) room (inp ▸ wd) (Steps.skip w z),
        by decide,SameOutside.refl _ _,by rw [inp,Int.natAbs_of_nonneg pos.le]⟩
    · have zero : z 5 = 0 := by simp [z,Finsupp.update_apply,next.zero]
      have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
      have minus := Steps.atom (w := w) (m := z) (.sub 63 5 63) (by intro d; simp [Named.Op.lower])
        (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,inp,w0,wd]; omega)
      refine ⟨_,4,Steps.ifFalse (r := (63:Reg)) (m := z) (by change ¬0 < z 63; omega) room (inp ▸ wd) minus,le_rfl,
        ((SameOutside.refl _ z).update (a := 63) (Finset.mem_insert_self ..) _).update (a := ctl)
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs))) 1,?_⟩
      simp [show ctl = 256 from rfl,Finsupp.update_apply,Named.Op.lower,bank,Op.eval,zero,inp,
        Int.ofNat_natAbs_of_nonpos (by omega : val ≤ 0)]
  obtain ⟨u,k,signed,bk,keep,out⟩ := arm
  refine ⟨u,_,start.seq (loop.seq (load.seq (signed.seq (Steps.skip w u)))),by unfold detSteps; omega,kZ.trans keep,?_⟩
  exact out.trans (congrArg (fun j : ℕ => (j : ℤ)) (last a))

theorem detSteps_le (n : ℕ) : detSteps n ≤ 100*(n+1)^4 := by
  have h := Nat.mul_le_mul_right (passMax n+3) (Nat.sub_le n 1)
  calc detSteps n ≤ 1+(n*(passMax n+3)+3)+1+4 := by unfold detSteps; omega
       _ ≤ _ := by unfold passMax rowMax; ring_nf; omega

theorem determinant_execution (a : Input) (ell : ℚ) (w : Window) (m : Memory) (mb : MatrixBank a ell w m)
    (cap : matrixBase a w+3*(a.n*a.n) ≤ w.hi) (width : stdWidth a ≤ w.width) :
    ∃ u k, Steps w determinant m u k ∧ k ≤ 100*(a.n+1)^4 ∧ SameOutside (footprint w) m u ∧
      ReadResult a ell u ∧ u 63 = (↑(integers a.B).det.natAbs : ℤ) ∧
      u 0 = m 0 ∧ u 1 = m 1 ∧ u 2 = m 2 := by
  obtain ⟨u,k,path,bound,frame,det⟩ := determinant_path a ell w m mb cap width
  let l := buffers a w cap
  have lf : w.ptr ≤ l.f := by change w.ptr ≤ matrixBase a w+a.n*a.n; unfold matrixBase; omega
  have lg : w.ptr ≤ l.g := by change w.ptr ≤ matrixBase a w+2*(a.n*a.n); unfold matrixBase; omega
  have lowF := l.lowF; have lowG := l.lowG
  have capF := l.capF; have capG := l.capG
  have small : insert 63 outerRegs ⊆ Finset.range 258 := by decide
  have fixed (i : ℕ) (low : i ≤ 257) (outside : i ∉ insert 63 outerRegs) : u i = m i := by
    apply frame i
    change i ∉ insert 63 (workSet l)
    simp only [workSet,Finset.mem_insert,Finset.mem_union,cellRange,Finset.mem_Ico] at outside ⊢
    rintro (eqn|reg|slot|slot)
    · exact outside (Or.inl eqn)
    · exact outside (Or.inr reg)
    all_goals omega
  have sub : insert 63 (workSet l) ⊆ footprint w := by
    intro i hi
    simp only [workSet,Finset.mem_insert,Finset.mem_union,cellRange,Finset.mem_Ico,footprint,Finset.mem_range] at hi ⊢
    rcases hi with cpp|gr|slot|slot
    · omega
    · exact Or.inl (Finset.mem_range.mp (small (Finset.mem_insert_of_mem gr)))
    all_goals omega
  refine ⟨u,k,path,bound.trans (detSteps_le _),frame.mono sub,?_,det,fixed _ (by decide) (by decide),
    fixed _ (by decide) (by decide),fixed _ (by decide) (by decide)⟩
  exact ⟨(fixed _ (by decide) (by decide)).trans mb.one,(fixed _ (by decide) (by decide)).trans mb.two,
    (fixed _ (by decide) (by decide)).trans mb.zero,(fixed _ (by decide) (by decide)).trans mb.dim,
    (fixed _ (by decide) (by decide)).trans mb.inputSize,(fixed _ (by decide) (by decide)).trans mb.dimSq,
    (fixed _ (by decide) (by decide)).trans mb.product,(fixed _ (by decide) (by decide)).trans mb.scaleNum,
    (fixed _ (by decide) (by decide)).trans mb.scaleDen⟩

end Bird
end LinftySVP.Layered.Main.Impl.Prime.Prepare
