import LinftySVP.Layered.Impl.ExactSmall.ScoringLaw

/-! The outer countdown visits every counter in decreasing order. The
incumbent code and its score are cached in registers 77 and 78. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def winner {n} (rows : List (Fin n → ℤ)) (R : ℕ) : ℕ → ℕ → ℕ
  | 0, best => best
  | k+1, best => winner rows R k (select R rows best k)

theorem winner_scanFrom {n} {A : C5.Mat n n} {H D} (table : Scaled A H D) (pos : 0 < D)
    (k : ℕ) (hk : k ≤ C14.count n) (state : C5.Run (C14.Code n)) :
    winner (List.ofFn H) (C14.radius n) k state.out.val = (C14.scanFrom A k hk state).out.val := by
  induction k generalizing state with
  | zero => rfl
  | succ k ih =>
    let trial : C14.Code n := ⟨k,hk⟩
    rw [winner,show select (C14.radius n) (List.ofFn H) state.out.val k =
      (C14.visit A state.out trial).out.val from select_visit table pos state.out trial]
    exact ih (by omega) (state >>= fun b => C14.visit A b trial)

namespace Search

def prepare : Ops := [.sub 75 75 66,.add 70 75 74,.add 60 76 74,.add 71 69 74,.const 72 0]
def difference : Ops := [.sub 73 78 72]
def save : Ops := [.add 77 70 74,.add 78 72 74]
def takeIf : Text := .ifPos 72 (.ifPos 73 (block save) .skip) .skip
def choose : Text := .seq (block difference) takeIf
def body : Text := .seq (block prepare) (.seq Score.code choose)
def code : Text := .whilePos 75 body
def writes : Finset ℕ := Score.writes ∪ {70,75,77,78}
def testWrites : Finset ℕ := {ctl,73,77,78}

structure Inputs (m : Memory) (n R p : ℕ) : Prop where
  base : m 63 = (2*R+1 : ℕ)
  radius : m 64 = R
  one : m 66 = 1
  dim : m 69 = n
  zero : m 74 = 0
  matrix : m 76 = p

theorem Inputs.keep {m u : Memory} {n R p} (a : Inputs m n R p) (same : SameOutside writes m u) :
    Inputs u n R p :=
  ⟨(same 63 (by decide)).trans a.base,(same 64 (by decide)).trans a.radius,
    (same 66 (by decide)).trans a.one,(same 69 (by decide)).trans a.dim,
    (same 74 (by decide)).trans a.zero,(same 76 (by decide)).trans a.matrix⟩

private theorem test {w : Window} {m : Memory} {a b best trial : ℕ} (room : 256 < w.hi)
    (flag : m 73 = (a : ℤ)-b) (oldKey : m 77 = best) (old : m 78 = a)
    (key : m 70 = trial) (fresh : m 72 = b) (zero : m 74 = 0)
    (fw : bits (m 73) ≤ (w.env 0).width) (bw : bits (m 72) ≤ (w.env 0).width)
    (tw : bits (m 70) ≤ (w.env 0).width) :
    ∃ u k, Steps w takeIf m u k ∧ k ≤ 4 ∧ SameOutside testWrites m u ∧
      u 77 = ((if 0 < b ∧ b < a then trial else best : ℕ) : ℤ) ∧
      u 78 = ((if 0 < b ∧ b < a then b else a : ℕ) : ℤ) := by
  by_cases positive : 0 < m 72
  · by_cases improve : 0 < m 73
    · have safe : safeBlock w save m := by
        simp [save,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
          operands,Finsupp.update_apply,zero,show bits 0 = 0 from rfl]; omega
      have touch : writesIn testWrites save m := by simp [save,writesIn,testWrites,Named.Op.lower,bank,Op.writeAddress]
      have keep := Steps.ifTrue (r := (73 : Fin 256)) (b := .skip) improve room fw (Steps.block _ safe)
      refine ⟨_,_,Steps.ifTrue (r := (72 : Fin 256)) positive room bw keep,by decide,evalBlock_frame touch,?_⟩
      have yes : 0 < b ∧ b < a := by omega
      simp [evalBlock,save,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,key,fresh,yes]
    · have no : ¬ (0 < b ∧ b < a) := by omega
      have skipRun := Steps.ifFalse (r := (73 : Fin 256)) (a := block save) improve room fw (Steps.skip w m)
      refine ⟨_,_,Steps.ifTrue (r := (72 : Fin 256)) positive room bw skipRun,by decide,
        (SameOutside.refl _ _).update (by decide) 1,?_⟩
      simp [show ctl = 256 from rfl,Finsupp.update_apply,oldKey,old,no]
  · have no : ¬ (0 < b ∧ b < a) := by omega
    refine ⟨_,_,Steps.ifFalse (r := (72 : Fin 256)) positive room bw (Steps.skip w m),by decide,
      (SameOutside.refl _ _).update (by decide) 1,?_⟩
    simp [show ctl = 256 from rfl,Finsupp.update_apply,oldKey,old,no]

private theorem choose_run {w : Window} {m : Memory} {a b best trial K : ℕ} (room : 256 < w.hi)
    (oldKey : m 77 = best) (old : m 78 = a) (key : m 70 = trial) (fresh : m 72 = b) (zero : m 74 = 0)
    (aw : a ≤ K) (bw : b ≤ K) (kw : K.size ≤ (w.env 0).width) (tw : trial.size ≤ (w.env 0).width) :
    ∃ u k, Steps w choose m u k ∧ k ≤ 5 ∧ SameOutside testWrites m u ∧
      u 77 = ((if 0 < b ∧ b < a then trial else best : ℕ) : ℤ) ∧
      u 78 = ((if 0 < b ∧ b < a then b else a : ℕ) : ℤ) := by
  have ab : addressBits a ≤ (w.env 0).width := (Nat.size_le_size aw).trans kw
  have bb : addressBits b ≤ (w.env 0).width := (Nat.size_le_size bw).trans kw
  have safe : safeBlock w difference m := by
    simp [difference,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      old,fresh]; omega
  have writesD : writesIn {73} difference m := by simp [difference,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let v := evalBlock difference m
  have same : SameOutside {73} m v := evalBlock_frame writesD
  have flag : v 73 = (a : ℤ)-b := by
    simp [v,evalBlock,difference,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,old,fresh]
  have vb := (same 72 (by decide)).trans fresh
  have vk := (same 70 (by decide)).trans key
  obtain ⟨u,k,path,kc,keep,out⟩ := test room flag ((same 77 (by decide)).trans oldKey)
    ((same 78 (by decide)).trans old) vk vb ((same 74 (by decide)).trans zero)
    (flag ▸ (Nat.size_le_size (by omega)).trans kw) (vb ▸ bb) (vk ▸ tw)
  exact ⟨u,_,(Steps.block _ safe).seq path,by change 1+k ≤ 5; omega,(same.mono (by decide)).trans keep,out⟩

private theorem prepare_run {w : Window} {m : Memory} {n R p left : ℕ} (regs : Inputs m n R p)
    (lr : m 75 = (left+1 : ℕ)) (room : 256 < w.hi) (pr : p ≤ w.hi) (dim : n ≤ w.hi)
    (width : (left+1).size ≤ (w.env 0).width) :
    let v := evalBlock prepare m
    Steps w (block prepare) m v 5 ∧ SameOutside {60,70,71,72,75} m v ∧ Score.Inputs v n R left ∧
      v 60 = (p : ℤ) ∧ v 71 = (n : ℤ) ∧ v 72 = 0 ∧ v 75 = (left : ℤ) := by
  obtain ⟨b,r,one,d,z,t⟩ := regs
  have nw : addressBits n ≤ (w.env 0).width := addressWidth dim
  have pw : addressBits p ≤ (w.env 0).width := addressWidth pr
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have lw : bits (↑(left+1 : ℕ) : ℤ) ≤ (w.env 0).width := width
  have sw : bits (left : ℤ) ≤ (w.env 0).width := (Nat.size_le_size (Nat.le_succ left)).trans width
  have safe : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,z,lr,one,d,t,show bits 0 = 0 from rfl]
    simp only [Nat.cast_succ] at lw
    change addressBits left ≤ _ at sw
    omega
  have touch : writesIn {60,70,71,72,75} prepare m := by simp [prepare,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩
  · constructor <;> simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,b,r,one,d,z,lr]
  · simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lr,one,d,z,t]

theorem upperCells {p : ℕ} (h : 256 < p) : p ∉ writes := by
  simp [writes,Score.writes,Row.writes,MaxAbs.writes,show ctl = 256 from rfl]; omega

private theorem oneProbe {w : Window} {m : Memory} {n R p left best K : ℕ} (rows : List (Fin n → ℤ))
    (length : rows.length = n) (regs : Inputs m n R p) (lr : m 75 = (left+1 : ℕ))
    (key : m 77 = best) (old : m 78 = score R best rows) (data : Cells m p (rowWords rows))
    (lo : 256 < p) (hi : p+n*n ≤ w.hi) (dim : n ≤ w.hi) (pos : 0 < R)
    (width : (left+1).size ≤ (w.env 0).width) (bw : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (bounds : ∀ f ∈ rows, R*mass (List.ofFn f) ≤ K) :
    ∃ u k, Steps w body m u k ∧ k ≤ (11*n+18)*n+13 ∧ SameOutside writes m u ∧
      u 75 = (left : ℤ) ∧ u 77 = (select R rows best left : ℤ) ∧ u 78 = (score R (select R rows best left) rows : ℤ) := by
  have room : 256 < w.hi := by omega
  let v := evalBlock prepare m
  obtain ⟨prep,keep,st,ptr,count,empty,leftReg⟩ := prepare_run regs lr room (by omega) dim width
  have mx : SameOutside writes m v := keep.mono (by decide)
  have data' : Cells v p (rowWords rows) := fun j hj => (mx _ (upperCells (by omega))).trans (data j hj)
  have small := (Nat.size_le_size (Nat.le_succ left)).trans width
  obtain ⟨t,i,calcScore,ic,frame,_,scoreVal⟩ := Score.run (a := 0) rows st ptr (by simpa [length] using count) empty
    data' lo (by simpa [length] using hi) (by simpa [length] using dim) pos small bw kw bounds (Nat.zero_le _)
  simp only [Nat.zero_max] at scoreVal
  have read (i : ℕ) (ht : i ∉ Score.writes) (hv : i ∉ ({60,70,71,72,75} : Finset ℕ)) :
      t i = m i := (frame i ht).trans (keep i hv)
  obtain ⟨u,j,choosePath,jc,cw,rkey,rscore⟩ := choose_run room ((read 77 (by decide) (by decide)).trans key)
    ((read 78 (by decide) (by decide)).trans old) ((frame 70 (by decide)).trans st.trial)
    scoreVal ((read 74 (by decide) (by decide)).trans regs.zero) (score_bound rows bounds)
    (score_bound rows bounds) kw small
  refine ⟨_,_,prep.seq (calcScore.seq choosePath),by rw [length] at ic; omega,
    mx.trans ((frame.mono (by decide)).trans (cw.mono (by decide))),
    (cw 75 (by decide)).trans ((frame 75 (by decide)).trans leftReg),rkey,?_⟩
  unfold select
  split
  · rename_i yes; simpa [yes] using rscore
  · rename_i no; simpa [no] using rscore

/-- The step count includes each matrix traversal, both signs of the
score comparison, the decrement, and all transfer instructions. -/
theorem run {w : Window} {m : Memory} {n R p left best K : ℕ} (rows : List (Fin n → ℤ))
    (length : rows.length = n) (regs : Inputs m n R p) (lr : m 75 = left) (key : m 77 = best)
    (old : m 78 = score R best rows) (data : Cells m p (rowWords rows)) (lo : 256 < p)
    (hi : p+n*n ≤ w.hi) (dim : n ≤ w.hi) (pos : 0 < R)
    (width : left.size ≤ (w.env 0).width) (bw : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (bounds : ∀ f ∈ rows, R*mass (List.ofFn f) ≤ K) :
    ∃ u k, Steps w code m u k ∧ k ≤ ((11*n+18)*n+16)*left+3 ∧ SameOutside writes m u ∧
      u 77 = (winner rows R left best : ℤ) ∧ u 78 = (score R (winner rows R left best) rows : ℤ) := by
  induction left generalizing m best with
  | zero =>
    have off : ¬ 0 < m 75 := by simp [lr]
    have rwid : bits (m 75) ≤ (w.env 0).width := lr ▸ Nat.zero_le _
    refine ⟨_,_,Steps.whileDone (r := (75 : Fin 256)) off (by change 256 < _; omega) rwid,by simp,
      (SameOutside.refl _ _).update (by decide) 1,?_⟩
    simpa [winner,show ctl = 256 from rfl,Finsupp.update_apply] using And.intro key old
  | succ left ih =>
    obtain ⟨v,i,path,ic,frame,remain,b,s⟩ := oneProbe rows length regs lr key old data lo hi dim pos width bw kw bounds
    have keep := frame.update (show ctl ∈ writes by decide) 1
    have transfer (z : ℕ) (h : z < 256) : (v.update ctl 1) z = v z := by
      simp [Finsupp.update_apply,show ctl = 256 from rfl,Nat.ne_of_lt h]
    obtain ⟨u,j,rest,jc,f,out⟩ := ih (regs.keep keep) ((transfer 75 (by decide)).trans remain)
      ((transfer 77 (by decide)).trans b) ((transfer 78 (by decide)).trans s)
      (fun l hl => (keep _ (upperCells (by omega))).trans (data l hl))
      ((Nat.size_le_size (Nat.le_succ _)).trans width)
    have on : 0 < m 75 := by rw [lr]; positivity
    refine ⟨_,_,Steps.whileMore (r := (75 : Fin 256)) on (by change 256 < _; omega) (lr ▸ width) path rest,
      ?_,keep.trans f,out⟩
    rw [Nat.mul_succ]; omega

end Search
end LinftySVP.Layered.Main.Impl.ExactSmall
