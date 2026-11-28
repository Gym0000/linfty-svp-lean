import LinftySVP.Layered.Impl.Leaf.InverseCopy

/-! Replace the same row in the source and working Bird matrices. This is
the integer matrix for one adjugate entry. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.ReplaceRow

open Algorithm Structured Model Kit
open Prime.Prepare.Bird (Layout Data MatrixData Values offset_lt)

private def seek : Ops :=
  [.mul 160 168 6,.add 164 60 160,.add 165 61 160,.add 160 164 5,.add 161 165 5,.add 162 6 5]
private def clearRow : Ops :=
  [.store 160 5,.store 161 5,.add 160 160 3,.add 161 161 3,.sub 162 162 3]
private def setUnit : Ops := [.add 160 164 169,.add 161 165 169,.store 160 3,.store 161 3]
def code : Text := .seq (block seek) (.seq (.whilePos 162 (block clearRow)) (block setUnit))

def rows (a f n : ℕ) := cellRange a n ∪ cellRange f n
def scratch : Finset ℕ := {160,161,162,164,165,256}
def writes (a f n : ℕ) := scratch ∪ rows a f n
private def clearScratch : Finset ℕ := {160,161,162,256}
private def clearWrites (a f n : ℕ) := clearScratch ∪ rows a f n

def replace (A : Values) (i j : ℕ) : Values :=
  fun r c => if r=j then if c=i then 1 else 0 else A r c

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "replace_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    seek,clearRow,setUnit,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_union,Finset.mem_Ico,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private structure Cursor (a f n : ℕ) (m : Memory) : Prop where
  a : m 160 = a
  f : m 161 = f
  n : m 162 = n
  one : m 3 = 1
  zero : m 5 = 0

private theorem clear_step {w : Window} {m : Memory} {a f n : ℕ}
    (cur : Cursor a f (n+1) m) (above : 257 < a) (sep : a < f)
    (space : f+1 ≤ w.hi) (rank : n+1 ≤ w.hi) :
    let u := evalBlock clearRow m
    Steps w (block clearRow) m u 5 ∧ SameOutside (clearWrites a f 1) m u ∧
      u a = 0 ∧ u f = 0 ∧ Cursor (a+1) (f+1) n (u.update ctl 1) := by
  obtain ⟨A,F,N,one,zero⟩ := cur
  have aw := address_word (w := w) (addr := a) (by omega)
  have fw := address_word (w := w) (addr := f) (by omega)
  have nw := address_word rank
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have xa : (a : ℤ)+1 = (a+1 : ℕ) := by omega
  have xf : (f : ℤ)+1 = (f+1 : ℕ) := by omega
  have xn : ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) := by omega
  have H (i : ℕ) (hi : i < 258) : i ≠ a ∧ i ≠ f := by omega
  have HA (i : ℕ) (hi : i < 258) : a ≠ i := by omega
  have HF (i : ℕ) (hi : i < 258) : f ≠ i := by omega
  have ctlEq : ctl = 256 := rfl
  have ne : a ≠ f := by omega
  have neq : f ≠ a := by omega
  have safe : safeBlock w clearRow m := by replace_eval
  have own : writesIn (clearWrites a f 1) clearRow m := by
    unfold clearWrites clearScratch rows cellRange
    replace_eval <;> tauto
  refine ⟨Steps.block _ safe,evalBlock_frame own,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩ <;> replace_eval

private theorem clear_path {w : Window} {m : Memory} {a f n : ℕ}
    (cur : Cursor a f n m) (above : 257 < a) (sep : a+n ≤ f)
    (space : f+n ≤ w.hi) :
    ∃ u, Steps w (.whilePos 162 (block clearRow)) m u (8*n+3) ∧ SameOutside (clearWrites a f n) m u ∧
      ∀ t < n, u (a+t) = 0 ∧ u (f+t) = 0 := by
  have ctlRoom : ctl < w.hi := by change 256 < w.hi; omega
  induction n generalizing a f m with
  | zero =>
    have de : m 162 = 0 := cur.n
    exact ⟨_,Steps.whileDone (by change ¬0 < m 162; omega) ctlRoom
      (de ▸ (Nat.zero_le _)),(SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) 1,
      fun t ht => by omega⟩
  | succ n ih =>
    have size : n+1 ≤ w.hi := by omega
    have b := cur.n
    obtain ⟨step,keep,headA,headF,next⟩ := clear_step cur above (by omega) (by omega) size
    let v := (evalBlock clearRow m).update ctl 1
    obtain ⟨u,rest,frame,tail⟩ := ih next (by omega) (by omega) (by omega)
    have together : clearWrites (a+1) (f+1) n ⊆ clearWrites a f (n+1) := by
      intro i h
      simp only [clearWrites,rows,cellRange,Finset.mem_union,Finset.mem_Ico] at h ⊢
      rcases h with h|h|h <;> first | exact Or.inl h | omega
    have first : clearWrites a f 1 ⊆ clearWrites a f (n+1) := by
      intro j h
      simp only [clearWrites,rows,cellRange,Finset.mem_union,Finset.mem_Ico] at h ⊢
      rcases h with h|h|h <;> first | exact Or.inl h | omega
    have ca : a ∉ clearWrites (a+1) (f+1) n := by simp [clearWrites,clearScratch,rows,cellRange]; omega
    have cf : f ∉ clearWrites (a+1) (f+1) n := by simp [clearWrites,clearScratch,rows,cellRange]; omega
    have on : 0 < m 162 := by rw [b]; positivity
    have frame' : SameOutside (clearWrites a f (n+1)) m v :=
      (keep.mono first).update (Finset.mem_union_left _ (by decide)) 1
    refine ⟨u,?_,frame'.trans (frame.mono together),?_⟩
    · rw [show 8*(n+1)+3 = 1+5+2+(8*n+3) by omega]
      exact Steps.whileMore on ctlRoom (b ▸ address_word size) step rest
    · intro t ht
      cases t with
      | zero =>
        have A : v a = 0 := by simpa [v,Finsupp.update_apply,show ctl = 256 from rfl,show a ≠ 256 by omega] using headA
        have F : v f = 0 := by simpa [v,Finsupp.update_apply,show ctl = 256 from rfl,show f ≠ 256 by omega] using headF
        exact ⟨by simpa using (frame a ca).trans A,by simpa using (frame f cf).trans F⟩
      | succ t =>
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 t] using tail t (by omega)

private theorem seek_path {w : Window} {m : Memory} {n a f j : ℕ}
    (dim : m 6 = n) (ra : m 60 = a) (rf : m 61 = f) (row : m 168 = j)
    (one : m 3 = 1) (zero : m 5 = 0) (above : 257 < a) (sep : a+n*n ≤ f)
    (space : f+n*n ≤ w.hi) (hj : j < n) :
    let u := evalBlock seek m
    Steps w (block seek) m u 6 ∧ SameOutside scratch m u ∧
      Cursor (a+j*n) (f+j*n) n u ∧ u 164 = (a+j*n : ℕ) ∧ u 165 = (f+j*n : ℕ) := by
  have np := Nat.le_mul_self n
  have jj : j*n ≤ n*n := Nat.mul_le_mul_right _ hj.le
  have aw := address_word (w := w) (addr := a) (by omega)
  have fw := address_word (w := w) (addr := f) (by omega)
  have jw := address_word (w := w) (addr := j) (by omega)
  have nw := address_word (w := w) (addr := n) (by omega)
  have prod := address_word (w := w) (addr := j*n) (by omega)
  have wa := address_word (w := w) (addr := a+j*n) (by omega)
  have wf := address_word (w := w) (addr := f+j*n) (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨Steps.block _ (by replace_eval),evalBlock_frame (by unfold scratch; replace_eval),
    ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> replace_eval

private theorem unit_path {w : Window} {m : Memory} {n a f i : ℕ}
    (atA : m 164 = a) (atF : m 165 = f) (col : m 169 = i)
    (one : m 3 = 1) (above : 257 < a) (sep : a+n ≤ f) (room : f+n ≤ w.hi) (ix : i < n) :
    let u := evalBlock setUnit m
    Steps w (block setUnit) m u 4 ∧ SameOutside ({160,161,a+i,f+i} : Finset ℕ) m u ∧
      u (a+i) = 1 ∧ u (f+i) = 1 := by
  have aw := address_word (w := w) (addr := a) (by omega)
  have fw := address_word (w := w) (addr := f) (by omega)
  have iw := address_word (w := w) (addr := i) (by omega)
  have wa := address_word (w := w) (addr := a+i) (by omega)
  have wf := address_word (w := w) (addr := f+i) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have sa : (a : ℤ)+i = (a+i : ℕ) := by omega
  have sf : (f : ℤ)+i = (f+i : ℕ) := by omega
  have na : a+i ≠ f+i := by omega
  have nf : f+i ≠ a+i := by omega
  have nA (j : ℕ) (hj : j < 258) : j ≠ a+i := by omega
  have nF (j : ℕ) (hj : j < 258) : j ≠ f+i := by omega
  have nAA (j : ℕ) (hj : j < 258) : a+i ≠ j := by omega
  have nFF (j : ℕ) (hj : j < 258) : f+i ≠ j := by omega
  refine ⟨Steps.block _ (by replace_eval),evalBlock_frame (by replace_eval),?_,?_⟩ <;>
    replace_eval

/-- Actual row slides, word stores and frame for a single cofactor
matrix. All rows other than the replacement retain their exact entries. -/
theorem path {w : Window} {n : ℕ} (l : Layout w n) {A : Values} {m : Memory}
    (data : Data l A A m) (ordered : l.a+n*n ≤ l.f) (i j : Fin n)
    (row : m 168 = j.val) (col : m 169 = i.val) :
    ∃ u, Steps w code m u (13+8*n) ∧ SameOutside (writes (l.a+j.val*n) (l.f+j.val*n) n) m u ∧
      Data l (replace A i.val j.val) (replace A i.val j.val) u := by
  let a := l.a+j.val*n
  let f := l.f+j.val*n
  have rowFits : j.val*n+n ≤ n*n := by
    have aux := Nat.mul_le_mul_right n j.isLt
    dsimp only [Nat.succ_eq_add_one] at aux
    rw [Nat.add_mul,Nat.one_mul] at aux
    exact aux
  have nRoom : f+n ≤ w.hi := by
    dsimp [f]; have := l.capF; omega
  have ahead : a+n ≤ f := by
    dsimp [a,f]
    have s := Nat.le_mul_self n
    omega
  have lower : 257 < a := by dsimp [a]; have := l.lowA; omega
  obtain ⟨first,ff,start,ap,fp⟩ := seek_path data.dim data.a data.f row data.one data.zero l.lowA ordered l.capF j.isLt
  obtain ⟨v,clear,cf,empty⟩ := clear_path start lower ahead nRoom
  have widen : clearWrites a f n ⊆ writes a f n :=
    Finset.union_subset_union (by decide) (by rfl)
  have tmp : SameOutside (writes a f n) m v := (ff.mono (Finset.subset_union_left ..)).trans (cf.mono widen)
  have no (r : ℕ) (low : r < 258) (ha : r ∉ clearScratch) : r ∉ clearWrites a f n := by
    simp [clearWrites,rows,cellRange,ha]
    omega
  obtain ⟨last,lf,hA,hF⟩ := unit_path ((cf 164 (no 164 (by decide) (by decide))).trans ap)
    ((cf 165 (no 165 (by decide) (by decide))).trans fp)
    (by
      apply (tmp 169 ?_).trans col
      simp [writes,scratch,rows,cellRange]; omega)
    (by
      apply (tmp 3 ?_).trans data.one
      simp [writes,scratch,rows,cellRange]; omega)
    lower ahead nRoom i.isLt
  have sub : ({160,161,a+i.val,f+i.val} : Finset ℕ) ⊆ writes a f n := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [writes,scratch,rows,cellRange,i.isLt]
  have frame := tmp.trans (lf.mono sub)
  have reg (r : ℕ) (low : r < 258) (avoid : r ∉ scratch) : evalBlock setUnit v r = m r := by
    apply frame r
    simp [writes,rows,cellRange,avoid]
    omega
  have row_pos (r c : ℕ) (notJ : r ≠ j.val) (cw : c<n) :
      r*n+c < j.val*n ∨ j.val*n+n ≤ r*n+c := by
    rcases lt_or_gt_of_ne notJ with hr|hr
    · have h := Nat.mul_le_mul_right n (show r+1 ≤ j.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      omega
    · have h := Nat.mul_le_mul_right n (show j.val+1 ≤ r by omega)
      rw [Nat.add_mul,Nat.one_mul] at h
      omega
  have addrA (r c : ℕ) (hr : r<n) (hc : c<n) : l.a+(r*n+c) < l.f :=
    (Nat.add_lt_add_left (offset_lt hr hc) _).trans_le ordered
  have addrF (r c : ℕ) : a+n ≤ l.f+(r*n+c) := by dsimp [a]; omega
  refine ⟨_,?_,frame,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [show 13+8*n = 6+((8*n+3)+4) by omega]
    exact first.seq (clear.seq last)
  · exact (reg 60 (by decide) (by decide)).trans data.a
  · exact (reg 61 (by decide) (by decide)).trans data.f
  · exact (reg 62 (by decide) (by decide)).trans data.g
  · exact (reg 6 (by decide) (by decide)).trans data.dim
  · exact (reg 3 (by decide) (by decide)).trans data.one
  · exact (reg 5 (by decide) (by decide)).trans data.zero
  · intro r hr c hc
    by_cases eq : r=j.val
    · subst r
      rw [← Nat.add_assoc]
      change evalBlock setUnit v (a+c) = _
      obtain ⟨old,_⟩ := empty c hc
      by_cases yes : c=i.val
      · subst c; simpa [replace] using hA
      · rw [replace,ite_eq_left rfl,ite_eq_right yes]
        exact (lf _ (by simp; omega)).trans old
    · rw [replace,ite_eq_right eq]
      exact (frame _ (by
        have h := row_pos r c eq hc
        have lt := addrA r c hr hc
        have low := l.lowA
        simp [writes,rows,scratch,cellRange,a,f]; omega)).trans (data.input r hr c hc)
  · intro r hr c hc
    by_cases eq : r=j.val
    · subst r
      rw [← Nat.add_assoc]
      change evalBlock setUnit v (f+c) = _
      obtain ⟨_,old⟩ := empty c hc
      by_cases yes : c=i.val
      · subst c; simpa [replace] using hF
      · rw [replace,ite_eq_left rfl,ite_eq_right yes]
        exact (lf _ (by simp; omega)).trans old
    · rw [replace,ite_eq_right eq]
      exact (frame _ (by
        have h := row_pos r c eq hc
        have lt := addrF r c
        have low := l.lowF
        simp [writes,rows,scratch,cellRange,a,f] at lt ⊢; omega)).trans (data.previous r hr c hc)

end LinftySVP.Layered.Main.Impl.Leaf.ReplaceRow
