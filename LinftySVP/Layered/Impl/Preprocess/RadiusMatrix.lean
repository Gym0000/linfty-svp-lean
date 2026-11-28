import LinftySVP.Layered.Impl.Preprocess.RadiusScan

/-! The physical outer scan counts columns and accumulates their maxima. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess.Radius

open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped BigOperators Classical

def columns {n : ℕ} (A : RationalBasis n) : List (List ℚ) := List.ofFn fun j => List.ofFn (col A j)
def sumColumn (p : Fraction) (qs : List ℚ) := p.plus (column qs)
def sumRadius {n : ℕ} (A : RationalBasis n) := (columns A).foldl sumColumn Fraction.zero

theorem sum_value {n : ℕ} (A : RationalBasis n) :
    (sumRadius A).value = (Superlattice.exactColumnRadius A : ℚ) := by
  have fold (qs : List (List ℚ)) (p : Fraction) :
      (qs.foldl sumColumn p).value = p.value + (qs.map (fun c => (column c).value)).sum := by
    induction qs generalizing p with
    | nil => simp
    | cons q qs ih => simp [ih,sumColumn,Fraction.plus_value,add_assoc]
  have h (j : Fin n) := column_value (col A j)
  simp [sumRadius,fold,columns,Superlattice.exactColumnRadius,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,h,NNRat.cast_sum,show Fraction.zero.value = 0 by simp [Fraction.zero,Fraction.value]]

def MatrixAt (m : Memory) (ptr stride : ℕ) (cols : List (List ℚ)) : Prop :=
  ∀ j (hj : j < cols.length), ColAt m (ptr+2*j) stride cols[j]

private theorem chunks {n k : ℕ} {m : Memory} {p : ℕ} (f : Fin n → List ℤ)
    (len : ∀ i, (f i).length = k) :
    Read m p (List.ofFn f).flatten → ∀ i, Read m (p+i.val*k) (f i) := by
  induction n generalizing p with
  | zero => exact fun _ i => i.elim0
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,read_append,len]
    rintro ⟨h0,ht⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have eq : p+k+j.val*k=p+j.succ.val*k := by rw [Fin.val_succ,Nat.succ_mul]; omega
      exact eq ▸ ih (fun t => f t.succ) (fun t => len t.succ) ht j

private theorem basis_row_length {n} (r : Vec n) : (wordsV r).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem matrix_read {n : ℕ} {m : Memory} {ptr : ℕ} {A : RationalBasis n}
    (input : Read m ptr (wordsB A)) :
    MatrixAt m (ptr+1) (2*n) (columns A) := by
  have rest : Read m (ptr+1) (List.ofFn (fun i => wordsV (A i))).flatten := (read_cons.mp input).2
  have row := chunks (fun i => wordsV (A i)) (fun i => basis_row_length (A i)) rest
  intro j hj
  have jn : j < n := by simpa [columns] using hj
  let jj : Fin n := ⟨j,jn⟩
  have got : (columns A)[j] = List.ofFn (col A jj) := by
    exact List.getElem_ofFn (f := fun k => List.ofFn (col A k)) (by simpa using jn)
  change ColAt m (ptr+1+2*j) (2*n) (columns A)[j]
  rw [got]
  intro i hi
  let ii : Fin n := ⟨i,(by simpa using hi)⟩
  have x := chunks (fun k => wordsQ (A ii k)) (k := 2) (fun _ => rfl) (row ii) jj
  have eq : ptr+1+ii.val*(2*n)+jj.val*2=ptr+1+2*j+i*(2*n) := by dsimp [ii,jj]; omega
  rw [eq,wordsQ,read_cons,read_cons] at x
  rw [List.getElem_ofFn]
  change PairAt m _ (A ii jj)
  exact ⟨x.1,x.2.1⟩

def startColumn : Ops := [.add 41 36 10,.add 42 5 10,.const 44 0,.const 45 1]
def advanceColumn : Ops := [.add 36 36 12,.sub 37 37 9]
def outerBody : Text := .seq (block startColumn)
  (.seq scanColumn (.seq (block plusOps) (block advanceColumn)))
def scanMatrix : Text := .whilePos 37 outerBody

structure MatrixCursor (m : Memory) (p n len : ℕ) : Prop where
  ptr : m 36 = p
  left : m 37 = len
  dim : m 5 = n
  stride : m 43 = (2*n : ℕ)
  one : m 9 = 1
  zero : m 10 = 0
  two : m 12 = 2

def matrixRegs : Finset ℕ :=
  columnRegs ∪ (plusRegs ∪ {36,37})

local macro "matrix_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,bank,
    Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands,Finsupp.update_apply,
    show ctl = 256 from rfl, *] <;> omega)

private theorem init_column {w : Window} {m : Memory} {p n len : ℕ}
    (h : MatrixCursor m p n len) (hi : p ≤ w.hi) (hn : n ≤ w.hi) (room : 257 < w.hi) :
    let u := evalBlock startColumn m
    Steps w (block startColumn) m u 4 ∧ SameOutside {41,42,44,45} m u ∧
      Position u p (2*n) n ∧ Fraction.zero.atRegs u 44 := by
  have ptr := h.ptr
  have dim := h.dim
  have zero := h.zero
  have wptr : addressBits p ≤ (w.env 0).width := addrWord w hi
  have wdim : addressBits n ≤ (w.env 0).width := addrWord w hn
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have safe : safeBlock w startColumn m := by unfold startColumn; matrix_eval
  have write : writesIn {41,42,44,45} startColumn m := by unfold startColumn; matrix_eval
  have keep := evalBlock_frame write
  refine ⟨Steps.block _ safe,keep,⟨?_,?_,(keep 43 (by decide)).trans h.stride,
    (keep 9 (by decide)).trans h.one,(keep 10 (by decide)).trans h.zero⟩,⟨?_,?_⟩⟩
  all_goals
    unfold startColumn
    try dsimp [Fraction.zero]
    matrix_eval

private theorem advance_column {w : Window} {m : Memory} {p n len : ℕ}
    (h : MatrixCursor m p n (len+1)) (hi : p ≤ w.hi) (hn : len+1 ≤ w.hi) (room : 257 < w.hi) :
    let u := evalBlock advanceColumn m
    Steps w (block advanceColumn) m u 2 ∧ SameOutside {36,37,ctl} m (u.update ctl 1) ∧
      MatrixCursor (u.update ctl 1) (p+2) n len := by
  obtain ⟨p',l,d,s,o,z,t⟩ := h
  have wp : addressBits p ≤ (w.env 0).width := addrWord w hi
  have wl : bits ((len : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (len : ℤ)+1 = ((len+1 : ℕ) : ℤ) by omega]
    exact addrWord w hn
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addrWord w (a := 2) (by omega)
  have safe : safeBlock w advanceColumn m := by unfold advanceColumn; matrix_eval
  have write : writesIn {36,37,ctl} advanceColumn m := by unfold advanceColumn; matrix_eval
  refine ⟨Steps.block _ safe,(evalBlock_frame write).update (by decide) _,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals unfold advanceColumn; matrix_eval

theorem matrix_scan {n B : ℕ} (nPos : 1 ≤ n) (bPos : 1 ≤ B) (cols : List (List ℚ))
    (dims : ∀ c ∈ cols, c.length = n) (words : ∀ c ∈ cols, ∀ q ∈ c, ∀ z ∈ wordsQ q, bits z ≤ B)
    {w : Window} {m : Memory} {ptr : ℕ} (reg : MatrixCursor m ptr n cols.length)
    (layout : MatrixAt m ptr (2*n) cols) (above : 257 < ptr)
    (room : ptr+2*cols.length+n*(2*n) ≤ w.hi)
    (pairWidth : 2*B+1 ≤ (w.env 0).width) (j : ℕ)
    (acc : Fraction) (holdsAcc : acc.atRegs m 38) (aw : acc.width (j*(B+1)+1))
    (fit : (j+cols.length)*(B+1)+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w scanMatrix m u k ∧ k ≤ (18*n+16)*cols.length+3 ∧
      SameOutside matrixRegs m u ∧
      (cols.foldl sumColumn acc).atRegs u 38 ∧ (cols.foldl sumColumn acc).width ((j+cols.length)*(B+1)+1) := by
  induction cols generalizing m ptr j acc with
  | nil =>
    have off : m 37 = 0 := reg.left
    let u := m.update ctl 1
    have keep : SameOutside matrixRegs m u := (SameOutside.refl _ _).update (by decide) _
    exact ⟨u,3,Steps.whileDone (r := 37) (by simp [off]) (by (change 256 < w.hi; omega)) (by
      change bits (m 37) ≤ _; rw [off]; exact Nat.zero_le _),by simp,keep,
      ⟨by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using holdsAcc.1,
       by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using holdsAcc.2⟩,
      by simpa using aw⟩
  | cons qs cols ih =>
    have cap : ptr+2*(cols.length+1)+n*(2*n) ≤ w.hi := room
    have dim := dims qs (by simp)
    have nSq : n ≤ n*(2*n) := by
      simpa using Nat.le_mul_of_pos_right n (show 0 < 2*n by omega)
    have top : 257 < w.hi := by omega
    let t := evalBlock startColumn m
    obtain ⟨enter,et,pt,zt⟩ := init_column reg (by omega) (by omega) top
    have head : ColAt m ptr (2*n) qs := by
      have h := layout 0 (by simp)
      change ColAt m (ptr+2*0) (2*n) qs at h
      simpa only [Nat.mul_zero,Nat.add_zero] using h
    have col : ColAt t ptr (2*n) qs := by
      intro k hk
      obtain ⟨a,b⟩ := head k hk
      exact ⟨(et _ (by simp; omega)).trans a,(et _ (by simp; omega)).trans b⟩
    have wb := words qs (by simp)
    obtain ⟨v,i,scan,ic,cv,hv⟩ := column_scan pairWidth qs wb (dim.symm ▸ pt) col above (by omega)
      (by (rw [dim]; omega)) Fraction.zero zt ⟨Nat.zero_le _,bPos⟩
    have sumIn : acc.atRegs v 38 :=
      ⟨(cv 38 (by decide)).trans ((et 38 (by decide)).trans holdsAcc.1),
       (cv 39 (by decide)).trans ((et 39 (by decide)).trans holdsAcc.2)⟩
    have newW : (j*(B+1)+1)+B+1 = (j+1)*(B+1)+1 := by ring
    have inb : (j+1)*(B+1)+1 ≤ (w.env 0).width :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simp : j+1 ≤ j+(qs::cols).length)) _).trans fit
    let b := evalBlock plusOps v
    obtain ⟨plus,bk,hb⟩ := plus_run acc (column qs) sumIn hv aw (column_width bPos wb)
      (by omega) (newW ▸ inb)
    have unchanged (r : ℕ) (a : r ∉ plusRegs) (c : r ∉ columnRegs)
        (d : r ∉ ({41,42,44,45} : Finset ℕ)) : b r = m r :=
      (bk r a).trans ((cv r c).trans (et r d))
    have br : MatrixCursor b ptr n (cols.length+1) := by
      constructor
      all_goals first
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.ptr
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.left
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.dim
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.stride
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.one
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.zero
      | exact (unchanged _ (by decide) (by decide) (by decide)).trans reg.two
    obtain ⟨move,stepKeep,nr⟩ := advance_column br (by omega) (by omega) top
    let u := (evalBlock advanceColumn b).update ctl 1
    have full : SameOutside matrixRegs m u :=
      ((et.mono (by decide)).trans ((cv.mono (by decide)).trans (bk.mono (by decide)))).trans
        (stepKeep.mono (by decide))
    have tail : MatrixAt u (ptr+2) (2*n) cols := by
      intro k hk i hi
      have data := layout (k+1) (by simpa using hk)
      change ColAt m (ptr+2*(k+1)) (2*n) cols[k] at data
      have e := data i hi
      rw [show ptr+2*(k+1) = ptr+2+2*k by omega] at e
      refine ⟨(scan_keeps (full.mono (by decide)) (Or.inr (by omega))).trans e.1,
        (scan_keeps (full.mono (by decide)) (Or.inr (by omega))).trans e.2⟩
    have after : (sumColumn acc qs).atRegs u 38 :=
      ⟨(stepKeep 38 (by decide)).trans hb.1,(stepKeep 39 (by decide)).trans hb.2⟩
    have wafter := Fraction.plus_width aw (column_width bPos wb)
    have eq : j+1+cols.length = j+(qs::cols).length := by simp only [List.length_cons]; omega
    obtain ⟨last,k,rest,cost,same,out,outW⟩ := ih
      (fun c hc => dims c (List.mem_cons_of_mem _ hc)) (fun c hc => words c (List.mem_cons_of_mem _ hc))
      nr tail (by omega) (by omega) (j+1) (sumColumn acc qs) after (newW ▸ wafter) (eq ▸ fit)
    have live : 0 < m 37 := by rw [reg.left]; simp
    have gw : bits (m 37) ≤ (w.env 0).width := reg.left ▸ addrWord w (by simp; omega)
    refine ⟨last,_,Steps.whileMore (r := 37) live (by change 256 < w.hi; omega) gw
      (enter.seq (scan.seq (plus.seq move))) rest,?_,full.trans same,out,eq ▸ outW⟩
    rw [dim] at ic
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem matrix_subset : matrixRegs ⊆ scanRegs := by decide

end LinftySVP.Layered.Main.Impl.Preprocess.Radius
