import LinftySVP.Layered.Impl.ExactSmall.Row
import LinftySVP.Layered.Impl.ExactSmall.Compare

/-! An entire probe over a row-major array of scaled numerators. The same
matrix cells serve every probe and every column of each row is read once. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def rowWords {n} (rows : List (Fin n → ℤ)) : List ℤ := rows.flatMap List.ofFn

def score {n} (R q : ℕ) : List (Fin n → ℤ) → ℕ
  | [] => 0
  | row :: rows => max (rowSum (2*R+1) R (List.ofFn row) q).natAbs (score R q rows)

theorem score_bound {n} {R q K : ℕ} (rows : List (Fin n → ℤ))
    (h : ∀ f ∈ rows, R*mass (List.ofFn f) ≤ K) : score R q rows ≤ K := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    exact max_le ((rowSum_abs ..).trans (h f (by simp))) (ih (fun g hg => h g (by simp [hg])))

namespace Score

def startRow : Ops := [.add 61 69 74, .add 62 70 74, .const 65 0]
def nextRow : Ops := [.sub 71 71 66]
def body : Text := .seq (block startRow) (.seq Row.code (.seq MaxAbs.code (block nextRow)))
def code : Text := .whilePos 71 body
def writes : Finset ℕ := Row.writes ∪ MaxAbs.writes ∪ {71}

structure Inputs (m : Memory) (n R q : ℕ) : Prop where
  base : m 63 = (2*R+1 : ℕ)
  radius : m 64 = R
  one : m 66 = 1
  dim : m 69 = n
  trial : m 70 = q
  zero : m 74 = 0

theorem Inputs.keep {m u : Memory} {n R q} (a : Inputs m n R q) (same : SameOutside writes m u) :
    Inputs u n R q :=
  ⟨(same 63 (by decide)).trans a.base,(same 64 (by decide)).trans a.radius,
    (same 66 (by decide)).trans a.one,(same 69 (by decide)).trans a.dim,
    (same 70 (by decide)).trans a.trial,(same 74 (by decide)).trans a.zero⟩

theorem start_run {w : Window} {m : Memory} {p n q R : ℕ} (pr : m 60 = p)
    (regs : Inputs m n R q) (room : 256 < w.hi) (nw : n.size ≤ (w.env 0).width)
    (qw : q.size ≤ (w.env 0).width) :
    let u := evalBlock startRow m
    Steps w (block startRow) m u 3 ∧ SameOutside {61,62,65} m u ∧ Row.StateAt u p n q R 0 := by
  obtain ⟨base,radius,one,dim,trial,zero⟩ := regs
  have dn : addressBits n ≤ (w.env 0).width := nw
  have cq : addressBits q ≤ (w.env 0).width := qw
  have safe : safeBlock w startRow m := by
    simp [startRow,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,dim,trial,zero,show bits 0 = 0 from rfl]
    omega
  have touched : writesIn {61,62,65} startRow m := by
    simp [startRow,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  constructor <;> simp [startRow,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    pr,base,radius,one,dim,trial,zero]

theorem advance_run {w : Window} {m : Memory} {left : ℕ}
    (count : m 71 = (left+1 : ℕ)) (one : m 66 = 1) (room : 256 < w.hi) (cw : left+1 ≤ w.hi) :
    let u := evalBlock nextRow m
    Steps w (block nextRow) m u 1 ∧ SameOutside {71} m u ∧ u 71 = (left : ℤ) := by
  have width : bits (↑(left+1 : ℕ) : ℤ) ≤ (w.env 0).width := addressWidth cw
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w nextRow m := by
    simp [nextRow,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,count,one]
    simp only [Nat.cast_add,Nat.cast_one] at width; omega
  have touch : writesIn {71} nextRow m := by simp [nextRow,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame touch,by
    simp [nextRow,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,count,one]⟩

private theorem oneRow {w : Window} {m : Memory} {n p q R K a left : ℕ} (f : Fin n → ℤ)
    (regs : Inputs m n R q) (pr : m 60 = p) (lr : m 71 = (left+1 : ℕ)) (ar : m 72 = a)
    (data : Cells m p (List.ofFn f)) (lo : 256 < p) (hi : p+n ≤ w.hi) (cr : left+1 ≤ w.hi)
    (positive : 0 < R) (qw : q.size ≤ (w.env 0).width) (bw : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (bound : R*mass (List.ofFn f) ≤ K) (old : a ≤ K) :
    ∃ u k, Steps w body m u k ∧ k ≤ 11*n+15 ∧ SameOutside writes m u ∧
      u 60 = (p+n : ℕ) ∧ u 71 = (left : ℤ) ∧
      u 72 = (max a (rowSum (2*R+1) R (List.ofFn f) q).natAbs : ℕ) := by
  have room : 256 < w.hi := by omega
  obtain ⟨start,sw,st⟩ := start_run pr regs room (addressWidth (show n ≤ w.hi by omega)) qw
  have data' : Cells (evalBlock startRow m) p (List.ofFn f) := by
    intro j hj
    exact (sw _ (by simp; omega)).trans (data j hj)
  obtain ⟨v,row,rwrt,ptr,sum⟩ := Row.run (List.ofFn f) p q R K 0
    (by simpa using st) data' lo (by simpa using hi) positive qw bw kw (by simpa using bound)
  simp only [zero_add,List.length_ofFn] at row ptr sum
  have av : v 72 = a := (rwrt 72 (by decide)).trans ((sw 72 (by decide)).trans ar)
  have zv : v 74 = 0 := (rwrt 74 (by decide)).trans ((sw 74 (by decide)).trans regs.zero)
  obtain ⟨t,i,mx,ic,mw,scoreVal⟩ := MaxAbs.run _ a K sum av zv room ((rowSum_abs ..).trans bound) old kw
  have tp : t 60 = (p+n : ℕ) := (mw 60 (by decide)).trans ptr
  have tc := (mw 71 (by decide)).trans ((rwrt 71 (by decide)).trans ((sw 71 (by decide)).trans lr))
  have one := (mw 66 (by decide)).trans ((rwrt 66 (by decide)).trans ((sw 66 (by decide)).trans regs.one))
  obtain ⟨endStep,ew,count⟩ := advance_run tc one room cr
  refine ⟨_,_,start.seq (row.seq (mx.seq endStep)),?_,
    (sw.mono (by decide)).trans ((rwrt.mono (by decide)).trans
      ((mw.mono (by decide)).trans (ew.mono (by decide)))),(ew 60 (by decide)).trans tp,count,
    (ew 72 (by decide)).trans scoreVal⟩
  omega

/-- Arbitrary row count, including zero. Register 60 exits at the next row
and register 72 holds the maximum of the initial score and all row scores. -/
theorem run {w : Window} {m : Memory} {n p q R K a : ℕ} (rows : List (Fin n → ℤ))
    (regs : Inputs m n R q) (pr : m 60 = p) (lr : m 71 = rows.length) (ar : m 72 = a)
    (data : Cells m p (rowWords rows)) (lo : 256 < p) (hi : p+rows.length*n ≤ w.hi)
    (cr : rows.length ≤ w.hi) (positive : 0 < R) (qw : q.size ≤ (w.env 0).width)
    (bw : (2*R+1).size ≤ (w.env 0).width) (kw : K.size ≤ (w.env 0).width)
    (bounds : ∀ f ∈ rows, R*mass (List.ofFn f) ≤ K) (old : a ≤ K) :
    ∃ u k, Steps w code m u k ∧ k ≤ (11*n+18)*rows.length+3 ∧ SameOutside writes m u ∧
      u 60 = (p+rows.length*n : ℕ) ∧ u 72 = (max a (score R q rows) : ℕ) := by
  induction rows generalizing p a m with
  | nil =>
    have off : ¬ 0 < m 71 := by simp [lr]
    have width : bits (m 71) ≤ (w.env 0).width := lr ▸ Nat.zero_le _
    refine ⟨_,_,Steps.whileDone (r := (71 : Fin 256)) off (by change 256 < _; omega) width,by simp,
      (SameOutside.refl _ _).update (by decide) 1,?_,?_⟩
    · simpa [show ctl = 256 from rfl,Finsupp.update_apply] using pr
    · simpa [show ctl = 256 from rfl,Finsupp.update_apply,score] using ar
  | cons f fs ih =>
    simp only [List.length_cons,Nat.succ_mul] at hi lr cr
    have first : Cells m p (List.ofFn f) := by
      intro j hj
      simpa [rowWords,List.getElem_append_left hj] using data j
        (show j < (List.ofFn f ++ rowWords fs).length by simp only [List.length_append]; omega)
    have fb := bounds f (by simp)
    obtain ⟨v,i,step,ic,same,ptr,cnt,sc⟩ := oneRow f regs pr lr ar first lo (by omega) cr
      positive qw bw kw fb old
    have keep := same.update (show ctl ∈ writes by decide) 1
    have pv : (v.update ctl 1) 60 = (p+n : ℕ) := by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using ptr
    have cv : (v.update ctl 1) 71 = (fs.length : ℤ) := by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using cnt
    have sv : (v.update ctl 1) 72 = (max a (rowSum (2*R+1) R (List.ofFn f) q).natAbs : ℕ) := by
      simpa [show ctl = 256 from rfl,Finsupp.update_apply] using sc
    have rest : Cells (v.update ctl 1) (p+n) (rowWords fs) := by
      intro j hj
      have away : p+n+j ∉ writes := by
        simp [writes,Row.writes,MaxAbs.writes,show ctl = 256 from rfl]; omega
      rw [keep _ away,show p+n+j = p+(n+j) by omega,(data (n+j) (by simpa [rowWords] using hj))]
      change (List.ofFn f ++ rowWords fs)[n+j]'(by simpa using hj) = _
      rw [List.getElem_append_right (by simp)]
      apply getElem_congr_idx
      simp
    obtain ⟨u,j,path,jc,out,after,final⟩ := ih (regs.keep keep) pv cv sv rest (by omega) (by omega)
      (by omega) (fun g hg => bounds g (by simp [hg])) (max_le old ((rowSum_abs ..).trans fb))
    have on : 0 < m 71 := by rw [lr]; positivity
    have width : bits (m 71) ≤ (w.env 0).width := lr ▸ addressWidth cr
    refine ⟨u,_,Steps.whileMore (r := (71 : Fin 256)) on (by change 256 < _; omega) width step path,
      ?_,keep.trans out,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    · rw [after]; congr 1; simp only [List.length_cons,Nat.succ_mul]; omega
    · simpa only [score,max_assoc] using final

end Score
end LinftySVP.Layered.Main.Impl.ExactSmall
