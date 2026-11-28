import LinftySVP.Layered.Impl.Prime.BirdMath

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
open Algorithm Structured Model Kit

structure Layout (w : Window) (n : ℕ) where
  a : ℕ
  f : ℕ
  g : ℕ
  lowA : 257 < a
  lowF : 257 < f
  lowG : 257 < g
  capA : a+n*n ≤ w.hi
  capF : f+n*n ≤ w.hi
  capG : g+n*n ≤ w.hi
  af : Disjoint (cellRange a (n*n)) (cellRange f (n*n))
  ag : Disjoint (cellRange a (n*n)) (cellRange g (n*n))
  fg : Disjoint (cellRange f (n*n)) (cellRange g (n*n))

def Layout.swap {w n} (l : Layout w n) : Layout w n :=
  ⟨l.a,l.g,l.f,l.lowA,l.lowG,l.lowF,l.capA,l.capG,l.capF,l.ag,l.af,l.fg.symm⟩

def innerRegs : Finset ℕ := {72,75,76,77,78,79,256}
def rowRegs : Finset ℕ := innerRegs ∪ {70,71,73,74}

def MatrixData (n base : ℕ) (V : Values) (m : Memory) :=
  ∀ i < n, ∀ j < n, m (base+(i*n+j)) = V i j

structure Data {w n} (l : Layout w n) (A F : Values) (m : Memory) : Prop where
  a : m 60 = l.a
  f : m 61 = l.f
  g : m 62 = l.g
  dim : m 6 = n
  one : m 3 = 1
  zero : m 5 = 0
  input : MatrixData n l.a A m
  previous : MatrixData n l.f F m

theorem offset_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  simpa only [Nat.mul_comm n i] using index_lt hi hj

theorem in_matrix {n i j base : ℕ} (hi : i < n) (hj : j < n) :
    base+(i*n+j) ∈ cellRange base (n*n) :=
  Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (offset_lt hi hj) _⟩

theorem Data.keep {w n} {l : Layout w n} {A F m u} (h : Data l A F m)
    (fr : SameOutside (rowRegs ∪ cellRange l.g (n*n)) m u) : Data l A F u := by
  have fixed (i : ℕ) (lo : i ≤ 257) (away : i ∉ rowRegs) : u i = m i := fr i (by
    rw [Finset.mem_union]; rintro (bad|hi)
    · exact away bad
    · have := (Finset.mem_Ico.mp hi).1; have := l.lowG; omega)
  have read (base : ℕ) (V : Values) (data : MatrixData n base V m) (low : 257 < base)
      (disj : Disjoint (cellRange base (n*n)) (cellRange l.g (n*n))) : MatrixData n base V u := by
    intro i hi j hj
    have idx := in_matrix (base := base) hi hj
    have no : base+(i*n+j) ∉ rowRegs := by simp [rowRegs,innerRegs]; omega
    have avoid : base+(i*n+j) ∉ rowRegs ∪ cellRange l.g (n*n) :=
      fun z => (Finset.mem_union.mp z).elim no (Finset.disjoint_left.mp disj idx)
    exact (fr _ avoid).trans (data i hi j hj)
  exact ⟨(fixed _ (by decide) (by decide)).trans h.a,(fixed _ (by decide) (by decide)).trans h.f,
    (fixed _ (by decide) (by decide)).trans h.g,(fixed _ (by decide) (by decide)).trans h.dim,
    (fixed _ (by decide) (by decide)).trans h.one,(fixed _ (by decide) (by decide)).trans h.zero,
    read _ _ h.input l.lowA l.ag,read _ _ h.previous l.lowF l.fg⟩

structure Width {w n} (l : Layout w n) (A F : Values) (U M : ℕ) : Prop where
  unitPos : 1 ≤ U
  magnitudePos : 1 ≤ M
  input : magnitude n A U
  previous : magnitude n F M
  cap : bits ((2*n*(M*U) : ℕ) : ℤ) ≤ (w.env 0).width

theorem Width.word {w n l A F U M} (s : @Width w n l A F U M) (x : ℤ) (h : x.natAbs ≤ 2*n*(M*U)) :
    bits x ≤ (w.env 0).width := (cast_bits_le h).trans s.cap

private def diagOps : Ops := [.mul 78 72 6,.add 79 78 72,.add 79 61 79,.load 79 79,.add 76 76 79]
private def rhsOps : Ops := [.add 78 78 71,.add 78 60 78,.load 78 78]
private def dotOps : Ops := [.mul 79 70 6,.add 79 79 72,.add 79 61 79,.load 79 79,
  .mul 79 79 78,.add 77 77 79,.add 72 72 3,.sub 75 75 3]
private def innerOps : Ops := diagOps ++ (rhsOps ++ dotOps)

theorem eval_append (xs ys : Ops) (m : Memory) : evalBlock (xs++ys) m = evalBlock ys (evalBlock xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih => exact ih _

theorem safe_append {w m} (xs ys : Ops) (a : safeBlock w xs m) (b : safeBlock w ys (evalBlock xs m)) :
    safeBlock w (xs++ys) m := by
  induction xs generalizing m with
  | nil => exact b
  | cons z xs ih => exact ⟨a.1,a.2.1,ih a.2.2 b⟩

def inner : Text := .whilePos 75 (block innerOps)

private structure Accumulator (i j k n : ℕ) (d b : ℤ) (m : Memory) : Prop where
  row : m 70 = i
  col : m 71 = j
  index : m 72 = k
  left : m 75 = ((n-k : ℕ) : ℤ)
  diag : m 76 = d
  dot : m 77 = b

private theorem addrWord {w : Window} (i : ℕ) (hi : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hi).trans (by simp [Window.env]; omega)

private theorem address_cast (p i n j : ℕ) : ((p : ℤ)+((i : ℤ)*n+j)).toNat = p+(i*n+j) := by
  simpa only [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]

set_option maxHeartbeats 1200000
private theorem inner_step {w n A F U M} {l : Layout w n} (width : Width l A F U M)
    (i j k : ℕ) (d b : ℤ) (m : Memory) (state : Data l A F m)
    (acc : Accumulator i j k n d b m) (hi : i < n) (hj : j < n) (hk : k < n)
    (dc : d.natAbs ≤ k*M) (bc : b.natAbs ≤ k*(M*U)) :
    let u := evalBlock innerOps m
    Steps w (block innerOps) m u 16 ∧ SameOutside innerRegs m u ∧
      Accumulator i j (k+1) n (d+F k k) (b+F i k*A k j) u := by
  obtain ⟨Areg,Freg,Greg,dim,one,zero,mat,prev⟩ := state
  obtain ⟨row,col,idx,left,diag,dot⟩ := acc
  have lowA := l.lowA; have lowF := l.lowF
  have topA := l.capA; have topF := l.capF
  have room : 256 < w.hi := by omega
  have cD := prev k hk k hk
  have ik := offset_lt hi hk; have kj := offset_lt hk hj; have kk := offset_lt hk hk
  have n2 : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  have word₁ := addrWord (w := w) 1 (by omega)
  have wn : addressBits n ≤ _ := addrWord (w := w) n (by omega)
  have wi : addressBits i ≤ _ := addrWord (w := w) i (by omega)
  have wj : addressBits j ≤ _ := addrWord (w := w) j (by omega)
  have wk : addressBits k ≤ _ := addrWord (w := w) k (by omega)
  have wl : bits (↑(n-k : ℕ) : ℤ) ≤ _ := addrWord (w := w) (n-k) (by omega)
  have wl' : addressBits (n-k) ≤ _ := wl
  have diff : bits ((n : ℤ)-k) ≤ (w.env 0).width := by rw [← Nat.cast_sub hk.le]; exact wl
  have wa : addressBits l.a ≤ _ := addrWord (w := w) l.a (by omega)
  have wf : addressBits l.f ≤ _ := addrWord (w := w) l.f (by omega)
  have wkn : bits ((k : ℤ)*n) ≤ _ := addrWord (w := w) (k*n) (by omega)
  have win : bits ((i : ℤ)*n) ≤ _ := addrWord (w := w) (i*n) (by omega)
  have wik : bits ((i : ℤ)*n+k) ≤ _ := addrWord (w := w) (i*n+k) (by omega)
  have wkj : bits ((k : ℤ)*n+j) ≤ _ := addrWord (w := w) (k*n+j) (by omega)
  have wkk : bits ((k : ℤ)*n+k) ≤ _ := addrWord (w := w) (k*n+k) (by omega)
  have wfa : bits ((l.f : ℤ)+((i : ℤ)*n+k)) ≤ _ := addrWord (w := w) (l.f+(i*n+k)) (by omega)
  have wfb : bits ((l.f : ℤ)+((k : ℤ)*n+k)) ≤ _ := addrWord (w := w) (l.f+(k*n+k)) (by omega)
  have waa : bits ((l.a : ℤ)+((k : ℤ)*n+j)) ≤ _ := addrWord (w := w) (l.a+(k*n+j)) (by omega)
  let cap := 2*n*(M*U)
  have npos : 0 < n := by omega
  have mm : M ≤ M*U := Nat.le_mul_of_pos_right _ width.unitPos
  have uu : U ≤ M*U := Nat.le_mul_of_pos_left _ width.magnitudePos
  have prod : M*U ≤ cap := Nat.le_mul_of_pos_left _ (by positivity)
  have sum : n*(M*U) ≤ cap := Nat.mul_le_mul_right _ (by omega)
  have dW := width.word d (dc.trans ((Nat.mul_le_mul hk.le mm).trans sum))
  have bW := width.word b (bc.trans ((Nat.mul_le_mul_right _ hk.le).trans sum))
  have aW := width.word _ ((width.input k hk j hj).trans (uu.trans prod))
  have fW := width.word _ ((width.previous i hi k hk).trans (mm.trans prod))
  have diagW := width.word _ ((width.previous k hk k hk).trans (mm.trans prod))
  have mulW := width.word (F i k*A k j) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul
    (width.previous i hi k hk) (width.input k hk j hj)).trans prod)
  let u := evalBlock diagOps m
  let v := evalBlock rhsOps u
  let z := evalBlock dotOps v
  have ku : SameOutside ({76,78,79}:Finset ℕ) m u := evalBlock_frame (ops := diagOps) (by
    simp [diagOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have kv : SameOutside ({78}:Finset ℕ) u v := evalBlock_frame (ops := rhsOps) (by
    simp [rhsOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have uv : SameOutside ({76,78,79}:Finset ℕ) m v := ku.trans (kv.mono (by decide))
  have first : safeBlock w diagOps m ∧ u 76 = d+F k k ∧ u 78 = ((k*n : ℕ) : ℤ) := by
    simp (disch := omega) [u,diagOps,safeBlock,evalBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,Freg,dim,idx,diag,address_cast,cD]
    simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right,ite_eq_left,address_cast,cD,
      ite_true,ite_false]; (repeat' apply And.intro) <;> first | assumption | trivial | omega | rfl
  have ua := (ku 60 (by decide)).trans Areg
  have uj := (ku 71 (by decide)).trans col
  have ur := (ku _ (by simp; omega)).trans (mat k hk j hj)
  have second : safeBlock w rhsOps u ∧ v 78 = A k j := by
    simp (disch := omega) [v,rhsOps,safeBlock,evalBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ua,uj,first.2.2,address_cast,ur]
    simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right,ite_eq_left,address_cast,ur,
      ite_true,ite_false]; (repeat' apply And.intro) <;> first | assumption | trivial | omega | rfl
  have vf := (uv 61 (by decide)).trans Freg
  have vi := (uv 70 (by decide)).trans row
  have vk := (uv 72 (by decide)).trans idx
  have vn := (uv 6 (by decide)).trans dim
  have vl := (uv 75 (by decide)).trans left
  have vb := (uv 77 (by decide)).trans dot
  have v1 := (uv 3 (by decide)).trans one
  have vread := (uv _ (by simp; omega)).trans (prev i hi k hk)
  have va := second.2
  have third : safeBlock w dotOps v ∧ z 77 = b+F i k*A k j ∧ z 72 = ((k+1 : ℕ) : ℤ) ∧ z 75 = ((n-(k+1) : ℕ) : ℤ) := by
    simp (disch := omega) [z,dotOps,safeBlock,evalBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,vf,vi,vk,vn,vl,vb,v1,va,address_cast,vread]
    simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right,ite_eq_left,address_cast,vread,
      ite_true,ite_false]; (repeat' apply And.intro) <;> first | assumption | trivial | omega | rfl
  have kz : SameOutside ({72,75,77,79}:Finset ℕ) v z := evalBlock_frame (ops := dotOps) (by
    simp [dotOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have all : SameOutside innerRegs m z := (uv.mono (by decide)).trans (kz.mono (by decide))
  have eqn : evalBlock innerOps m = z := by simp only [innerOps,eval_append,z,v,u]
  refine ⟨Steps.block _ (safe_append _ _ first.1 (safe_append _ _ second.1 third.1)),eqn ▸ all,?_⟩
  rw [eqn]
  exact ⟨(all 70 (by decide)).trans row,(all 71 (by decide)).trans col,third.2.2.1,third.2.2.2,
    (kz 76 (by decide)).trans ((kv 76 (by decide)).trans first.2.1),third.2.1⟩

private theorem acc_transfer {i j k n d b m} (a : Accumulator i j k n d b m) :
    Accumulator i j k n d b (m.update ctl 1) := by
  obtain ⟨row,col,idx,left,diag,dot⟩ := a
  constructor <;> simp [show ctl = 256 from rfl,Finsupp.update_apply, *]

theorem inner_path {w n A F U M} {l : Layout w n} (width : Width l A F U M)
    (i j k : ℕ) (d b : ℤ) (m : Memory) (state : Data l A F m) (hi : i < n) (hj : j < n) (hk : k ≤ n)
    (row : m 70 = i) (col : m 71 = j) (index : m 72 = k) (left : m 75 = ((n-k : ℕ) : ℤ))
    (diag : m 76 = d) (dot : m 77 = b) (dc : d.natAbs ≤ k*M) (bc : b.natAbs ≤ k*(M*U)) :
    ∃ u, Steps w inner m u (19*(n-k)+3) ∧ SameOutside innerRegs m u ∧
      u 76 = d+BirdDet.sumFrom n k (fun l => F l l) ∧
      u 77 = b+BirdDet.sumFrom n k (fun l => F i l*A l j) := by
  have acc : Accumulator i j k n d b m := ⟨row,col,index,left,diag,dot⟩
  clear row col index left diag dot
  have room : 256 < w.hi := by have := l.lowA; have := l.capA; omega
  induction rem : n-k generalizing k d b m with
  | zero =>
    have kn : ¬k<n := by omega
    have off : m 75 = 0 := by rw [acc.left,rem]; rfl
    have run := Steps.whileDone (w := w) (r := (75:Reg)) (m := m) (body := block innerOps)
      (by change ¬0 < m 75; omega) room (off ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    exact ⟨_,by simpa only [inner,Nat.mul_zero,Nat.zero_add] using run,(SameOutside.refl innerRegs m).update (a := ctl) (by decide) 1,
      by simpa [BirdDet.sumFrom_stop _ _ _ kn,show ctl = 256 from rfl,Finsupp.update_apply] using acc.diag,
      by simpa [BirdDet.sumFrom_stop _ _ _ kn,show ctl = 256 from rfl,Finsupp.update_apply] using acc.dot⟩
  | succ jleft ih =>
    have lt : k < n := by omega
    obtain ⟨step,frame,upd⟩ := inner_step width i j k d b m state acc hi hj lt dc bc
    let z := (evalBlock innerOps m).update ctl 1
    have keep : SameOutside innerRegs m z := frame.update (by decide) 1
    have sub : innerRegs ⊆ rowRegs ∪ cellRange l.g (n*n) :=
      (by decide : innerRegs ⊆ rowRegs).trans (Finset.subset_union_left ..)
    have dB : (d+F k k).natAbs ≤ (k+1)*M := (Int.natAbs_add_le ..).trans (by
      rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add dc (width.previous k lt k lt))
    have bB : (b+F i k*A k j).natAbs ≤ (k+1)*(M*U) := (Int.natAbs_add_le ..).trans (by
      rw [Int.natAbs_mul,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add bc (Nat.mul_le_mul (width.previous i hi k lt) (width.input k lt j hj)))
    obtain ⟨u,rest,fr,outD,outB⟩ := ih (k+1) _ _ z (state.keep (keep.mono sub)) lt dB bB
      (acc_transfer upd) (by omega)
    have guard := acc.left
    have sw : bits (m 75) ≤ _ := guard ▸ addrWord (w := w) (n-k) (by
      have := l.capA; have := (Nat.le_mul_of_pos_right n (by omega : 0<n)); omega)
    have run := Steps.whileMore (r := (75:Reg)) (m := m) (by change 0 < m 75; omega)
      room sw step rest
    refine ⟨u,?_,keep.trans fr,?_,?_⟩
    · change Steps w (.whilePos 75 (block innerOps)) m u (19*(jleft+1)+3)
      convert run using 1; omega
    · rw [BirdDet.sumFrom_step _ _ _ lt,← add_assoc]; exact outD
    · rw [BirdDet.sumFrom_step _ _ _ lt,← add_assoc]; exact outB

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
