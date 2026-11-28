import LinftySVP.Layered.Impl.Build.DeliverLeft

/-! Write the parent merge descriptor after both ordered occurrence packets have
been placed consecutively. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words

private def sizeOps : Ops := [.load 183 182,.mul 183 183 154,.add 183 183 150,.add 184 182 183]

theorem append_address {x : Ctx} {m : Memory} (i : ℕ) (xs : List (Vec x.a.n))
    (count : m (x.lists i) = xs.length) (ptr : m 182 = x.lists i)
    (width : m 154 = (2*x.a.n : ℕ)) (one : m 150 = 1)
    (low : 257 ≤ x.lists i) (cap : x.lists i+(listWords xs).length < x.w.hi) :
    let z := evalBlock sizeOps m
    Steps x.w (block sizeOps) m z 4 ∧ SameOutside ({183,184} : Finset ℕ) m z ∧
      z 183 = (listWords xs).length ∧ z 184 = (x.lists i+(listWords xs).length : ℕ) := by
  have len := listWords_length xs
  have npos := x.a.valid.1
  have first := Nat.le_mul_of_pos_left xs.length (show 0 < 2*x.a.n by omega)
  have dim : 2*x.a.n ≤ x.w.hi := by
    obtain ⟨b,cur,l,r,ma,wi,ta,ls,room⟩ := page_order x i
    omega
  let size := xs.length*(2*x.a.n)
  let p := x.lists i
  let tr : List Instruction := [.load 183 182 p xs.length,.mul 183 183 154 xs.length (2*x.a.n),
    .add 183 183 150 size 1,.add 184 182 183 p (size+1)]
  have eqn : size+1 = (listWords xs).length := by rw [len]; dsimp [size]; rw [Nat.mul_comm xs.length]; omega
  have ok : PageTrace.check x.w {183,184} tr (PageTrace.initial m) := by
    simp [tr,p,size,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,ptr,count,width,one] <;> (repeat' apply And.intro) <;>
      first | omega | (rw [Nat.mul_comm xs.length]; omega)
  obtain ⟨path,fr,out⟩ := PageTrace.run (ctl_lt x) ok
  exact ⟨path,fr,eqn ▸ out.1 183,eqn ▸ out.1 184⟩

private def finishOps : Ops := [.add 158 181 150,.sub 173 177 158,.store 163 173,
  .add 166 156 150,.add 166 166 183,.add 166 166 175,.store 151 164]

structure MergeHeader (x : Ctx) (i k len : ℕ) (m : Memory) : Prop where
  active : m x.base = x.slot i
  stage : m (x.tail i) = (treeDepth x.a.n-k : ℕ)
  fields : Stored m (x.slot i+8) [0,0,(x.wire i : ℤ),(len : ℤ),(k : ℤ)]
  guard : m 4 = 1

def mergeWrites (x : Ctx) (i : ℕ) :=
  tempBank ∪ {x.base,x.tail i} ∪ Finset.Ico (x.slot i+8) (x.slot i+13)

private theorem finish_ops {w : Window} {m : Memory} (b f pos depth k len l r : ℕ)
    (base : m 151 = b) (active : m 164 = f) (tail : m 163 = pos) (td : m 177 = depth)
    (lev : m 181 = k) (pre : m 156 = len) (left : m 183 = l) (right : m 175 = r)
    (one : m 150 = 1) (lo : 257 < b) (bf : b ≤ f) (ft : f+13 < pos) (room : pos+1+l+r ≤ w.hi)
    (small : k+1 ≤ depth) (dh : depth ≤ w.hi) (lp : len ≤ pos) :
    let u := evalBlock finishOps m
    Steps w (block finishOps) m u 7 ∧ SameOutside ({158,173,166,b,pos} : Finset ℕ) m u ∧
      u b = f ∧ u pos = (depth-(k+1) : ℕ) ∧ u 158 = (k+1 : ℕ) ∧ u 166 = (len+1+l+r : ℕ) := by
  let tr : List Instruction := [.add 158 181 150 k 1,.sub 173 177 158 depth (k+1),
    .store 163 173 pos (depth-(k+1)),.add 166 156 150 len 1,.add 166 166 183 (len+1) l,
    .add 166 166 175 (len+1+l) r,.store 151 164 b f]
  have ok : PageTrace.check w {158,173,166,b,pos} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,Instruction.value,
      PageTrace.initial,base,active,tail,td,lev,pre,left,right,one] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨path,fr,out⟩ := PageTrace.run (by change 256 < _; omega) ok
  change PageTrace.Agrees (evalBlock finishOps m) (PageTrace.result tr (PageTrace.initial m)) at out
  refine ⟨path,fr,?_,?_,out.1 158,out.1 166⟩
  · simpa [tr,PageTrace.result,PageTrace.advance] using out.2 b (by omega)
  · simpa [tr,PageTrace.result,PageTrace.advance,show pos ≠ b by omega] using out.2 pos (by omega)

private theorem begin_fields {w : Window} {m : Memory} {f : ℕ} (active : m 164 = f) (hi : f+9 ≤ w.hi)
    (low : 257 < f) :
    let u := evalBlock (Controller.cursor 164 8) m
    Steps w (block (Controller.cursor 164 8)) m u 2 ∧ SameOutside ({170} : Finset ℕ) m u ∧ u 170 = (f+8 : ℕ) := by
  let tr : List Instruction := [.lit 170 8,.add 170 164 170 f 8]
  have ok : PageTrace.check w {170} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,active]; omega
  obtain ⟨path,fr,out⟩ := PageTrace.run (by change 256 < _; omega) ok
  exact ⟨path,fr,out.1 170⟩

def mergeEnd : Text := Controller.sequence [block finishOps,block (Controller.cursor 164 8),
  Moves.storeRegs [149,149,162,166,158],.atom (.const 4 1)]

theorem close_merge {x : Ctx} {i k l r : ℕ} {m : Memory}
    (base : m 151 = x.base) (active : m 164 = x.slot i) (tail : m 163 = x.tail i)
    (td : m 177 = treeDepth x.a.n) (lev : m 181 = k) (pre : m 156 = x.common.length)
    (left : m 183 = l) (right : m 175 = r) (one : m 150 = 1) (zero : m 149 = 0)
    (wire : m 162 = x.wire i) (small : k+1 ≤ treeDepth x.a.n) (cap : x.tail i+1+l+r ≤ x.w.hi) :
    ∃ u, Steps x.w mergeEnd m u 20 ∧ SameOutside (mergeWrites x i) m u ∧
      MergeHeader x i (k+1) (x.common.length+1+l+r) u := by
  obtain ⟨b,cur,le,ri,ma,wi,ta,ls,room⟩ := page_order x i
  have low := x.base_low
  have above := x.w.above
  have high := depth_in_window x
  obtain ⟨run,fr,top,stage,level,size⟩ := finish_ops x.base (x.slot i) (x.tail i) (treeDepth x.a.n) k
    x.common.length l r base active tail td lev pre left right one (by omega) b (by omega) cap small high (by omega)
  let v := evalBlock finishOps m
  have keep (a : ℕ) (h : a ∈ ({149,150,162,164} : Finset ℕ)) : v a = m a := by
    apply fr; simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢; omega
  obtain ⟨init,fi,cursor⟩ := begin_fields (w := x.w) ((keep 164 (by decide)).trans active) (by omega) (by omega)
  let q := evalBlock (Controller.cursor 164 8) v
  let input : List (Moves.Reg × ℕ) := [(149,0),(149,0),(162,x.wire i),(166,x.common.length+1+l+r),(158,k+1)]
  have read (j) (hj : j ∈ input) : j.1.val ≠ 170 ∧ q j.1.val = j.2 ∧ j.2 ≤ x.w.hi := by
    simp only [input,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h|h|h|h|h <;> subst j <;> refine ⟨by dsimp only; decide,?_,?_⟩
    all_goals first | exact (fi 149 (by decide)).trans ((keep 149 (by decide)).trans zero) |
      exact (fi 162 (by decide)).trans ((keep 162 (by decide)).trans wire) |
      exact (fi 166 (by decide)).trans size | exact (fi 158 (by decide)).trans level | (dsimp only; omega)
  obtain ⟨a,store,fa,arr,_⟩ := Moves.store_path (w := x.w) input (x.slot i+8) q cursor
    ((fi 150 (by decide)).trans ((keep 150 (by decide)).trans one))
    (by omega) (by change x.slot i+8+5 ≤ _; omega) read
  have flag : Steps x.w (.atom (.const (4 : Fin 256) 1)) a (a.update 4 1) 1 := by
    apply Steps.atom _ (by intro j h; cases h)
    change (∀ p ∈ [4], p < x.w.hi) ∧ ∀ z ∈ [1], bits z ≤ _
    have word : bits 1 ≤ (x.w.env 0).width := by change 1 ≤ _; simp [Window.env]
    simp [word]; omega
  have last (p : ℕ) (lo : 257 < p) (away : p < x.slot i+8 ∨ x.slot i+13 ≤ p) :
      (a.update 4 1) p = v p := by
    rw [Finsupp.update_apply,if_neg (show p ≠ 4 by omega),fa p (by
      simp [Moves.storeWrites,input]; omega),fi p (by simp; omega)]
  refine ⟨_,run.seq (init.seq (store.seq (flag.seq (Steps.skip _ _)))),?_,
    ⟨(last _ (by omega) (by omega)).trans top,(last _ (by omega) (by omega)).trans stage,?_,by simp⟩⟩
  · apply (fr.mono ?_).trans ((fi.mono ?_).trans ((fa.mono ?_).update (a := 4) ?_ 1))
    all_goals simp [mergeWrites,tempBank,Moves.storeWrites,input,Finset.subset_iff] <;> intros <;> omega
  · exact arr.keep (by intro p lo hi; simp [Finsupp.update_apply,show p ≠ 4 by omega])

end LinftySVP.Layered.Main.Impl.Build
