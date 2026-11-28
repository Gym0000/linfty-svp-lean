import LinftySVP.Layered.Impl.Merge.KeyDigit
import LinftySVP.Layered.Impl.Merge.Frame
import LinftySVP.Layered.Impl.Merge.Empty

/-! A key scan reads exactly one canonical pair per coordinate.
The packet lemmas locate both occurrence arrays without any assumptions on
the contents of the unused part of the caller's heap. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Key
open Algorithm Structured Model Search Kit
open Machine (Reg)

def Row {n} (m : Memory) (p : ℕ) (x : Vec n) := ∀ i, Cell m (p+2*i.val) (x i)

def OfRow {n} (c : Bool) (r : Radius) (x : Vec n) :=
  ClassVector.ofFn (fun i => digit c r (x i))

theorem right_key {n} (r : Radius) (x : Vec n) :
    OfRow false r x = ClassVector.ofFn (ternary r.value x) := by
  apply congrArg ClassVector.ofFn
  funext i
  exact category_eq r x i

theorem left_key {n} (r : Radius) (x : Vec n) :
    OfRow true r x = InternalWork.queryBounds (ternary r.value) x := by
  apply congrArg ClassVector.ofFn
  funext i
  exact congrArg InternalWork.complement (category_eq r x i)

def keyWrites := insert 102 writes

private theorem dec {w : Window} {m : Memory} {r : Reg} {a : ℕ} (read : m r.val = (a+1 : ℕ))
    (one : m 13 = 1) (room : 256 < w.hi) (fits : a+1 ≤ w.hi) :
    Steps w (.atom (.sub r r 13)) m (m.update r.val a) 1 := by
  have rr := r.isLt.trans room
  have word := Rank.address_word w fits
  have ow : bits ((a:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using word
  have o : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (show 1 ≤ w.hi by omega)
  have h := Steps.atom (w := w) (m := m) (.sub r r (13 : Reg)) (by simp [Named.Op.lower])
    (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,one,read] <;> first | assumption | omega)
  simpa [Named.Op.lower,bank,Op.eval,one,read] using h

private theorem remaining {n} {m z : Memory} {p : ℕ} {x : Vec (n+1)}
    (row : Row m p x) (high : 256 < p) (same : SameOutside keyWrites m z) :
    Row z (p+2) (Fin.tail x) := by
  intro i
  have old := row i.succ
  have ix : p+2+2*i.val = p+2*i.succ.val := by simp; omega
  change Cell z (p+2+2*i.val) (x i.succ)
  rw [ix]
  have keep (j : ℕ) (hj : p ≤ j) := same j (by
    simp only [keyWrites,writes,Finset.mem_insert,Finset.mem_singleton,not_or,show ctl = 256 from rfl]; omega)
  exact ⟨(keep _ (by omega)).trans old.num,(keep _ (by omega)).trans old.den⟩

private theorem loop {w : Window} (c : Bool) (r : Radius) (B : ℕ) {n} (x : Vec n)
    (m : Memory) (p v : ℕ) (reg : Constants m r) (row : Row m p x)
    (ptr : m 101 = p) (acc : m 100 = v) (count : m 102 = n)
    (high : 256 < p) (room : p+2*n ≤ w.hi) (cap : (v+1)*3^n ≤ w.hi)
    (sz : ∀ i, Size r (x i) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.countdown 102 (entry c)) m z k ∧ k ≤ 26*n+3 ∧
      SameOutside keyWrites m z ∧ z 100 = (v*3^n+(OfRow c r x).code.val : ℕ) := by
  have bankOK : ctl < w.hi := by change 256 < _; omega
  have cw : bits (m 102) ≤ (w.env 0).width := count ▸ Rank.address_word w (by omega)
  induction n generalizing m p v with
  | zero =>
    have off : ¬0 < m 102 := by omega
    have trace := Steps.whileDone (r := (102 : Reg)) (m := m) off bankOK cw
      (body := .seq (entry c) (.atom (.sub 102 102 13)))
    exact ⟨_,3,trace,by omega,(SameOutside.refl keyWrites m).update (by decide) 1,
      by simpa [OfRow,ClassVector.ofFn,ClassVector.code,show ctl = 256 from rfl,Finsupp.update_apply] using acc⟩
  | succ n ih =>
    have arith : (v+1)*3^(n+1) = (v*3+3)*3^n := by rw [pow_succ]; ring
    have vmax : v*3+3 ≤ w.hi := (Nat.le_mul_of_pos_right _ (by positivity)).trans (arith ▸ cap)
    obtain ⟨u,j,body,jc,frame,up,ua⟩ := entry_steps c r (x 0) p v B reg
      (by simpa using row 0) ptr acc high (by omega) (by omega) (sz 0) wide
    have cu := (frame 102 (by decide)).trans count
    have one := (frame 13 (by decide)).trans reg.one
    let t := (u.update 102 (n : ℤ)).update ctl 1
    have keep : SameOutside keyWrites m t :=
      ((frame.mono (by exact Finset.subset_insert ..)).update (by simp [keyWrites]) _).update (by decide) _
    let b := digit c r (x 0)
    have bound : (v*3+b.val+1)*3^n ≤ w.hi := by
      have h := b.isLt
      exact (Nat.mul_le_mul_right _ (show v*3+b.val+1 ≤ v*3+3 by omega)).trans (arith ▸ cap)
    have tail := ih (Fin.tail x) t (p+2) (v*3+b.val) (reg.preserve keep (by decide))
      (remaining row high keep)
      (by simpa [t,show ctl = 256 from rfl,Finsupp.update_apply] using up)
      (by simpa [t,show ctl = 256 from rfl,Finsupp.update_apply,b] using ua)
      (by simp [t,show ctl = 256 from rfl,Finsupp.update_apply]) (by omega) (by omega) bound
      (fun i => sz i.succ) (by simpa [t,show ctl = 256 from rfl,Finsupp.update_apply] using (Rank.address_word w (show n ≤ w.hi by omega)))
    obtain ⟨z,k,rest,kc,fr,out⟩ := tail
    have trace := Steps.whileMore (r := (102 : Reg)) (m := m) (by change 0 < m 102; omega)
      bankOK cw (body.seq (dec (r := (102 : Reg)) (m := u) cu one bankOK (by omega))) rest
    refine ⟨_,_,trace,by omega,keep.trans fr,?_⟩
    have eqn : v*3^(n+1)+(OfRow c r x).code.val =
        (v*3+b.val)*3^n+(OfRow c r (Fin.tail x)).code.val := by
      change v*3^(n+1)+(b.val*3^n+(OfRow c r (Fin.tail x)).code.val) = _
      rw [pow_succ]; ring
    rw [eqn]; exact out

/-- The result is the exact code used by histogram construction or by
queryBounds. This includes all sign checks, loop transfers and the final exit. -/
theorem steps {w : Window} {m : Memory} {n} (c : Bool) (ptr : Reg) (r : Radius) (x : Vec n)
    (p B : ℕ) (reg : Constants m r) (row : Row m p x) (pr : m ptr.val = p) (dim : m 40 = n)
    (high : 256 < p) (room : p+2*n ≤ w.hi) (cap : 3^n ≤ w.hi)
    (size : ∀ i, Size r (x i) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.key ptr c) m z k ∧ k ≤ 26*n+6 ∧ SameOutside keyWrites m z ∧
      z 100 = ((OfRow c r x).code.val : ℕ) := by
  let ops : Ops := [Machine.mov 101 ptr,Machine.mov 102 40,.const 100 0]
  let u := evalBlock ops m
  have wp' : addressBits p ≤ (w.env 0).width := Rank.address_word w (show p ≤ w.hi by omega)
  have wn' : addressBits n ≤ (w.env 0).width := Rank.address_word w (show n ≤ w.hi by omega)
  have low := ptr.isLt
  have hz := reg.zero
  have safe : safeBlock w ops m := by
    simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,pr,dim,hz,show bits (0:ℤ)=0 from rfl] <;> omega
  have keep : SameOutside keyWrites m u :=
    evalBlock_frame (ops := ops) (by simp [ops,Machine.mov,writesIn,keyWrites,writes,Named.Op.lower,bank,Op.writeAddress])
  have state : u 101 = p ∧ u 102 = n ∧ u 100 = 0 := by
    simp [u,ops,evalBlock,Machine.mov,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pr,dim,hz]
  have kept (j : ℕ) (hj : p ≤ j) := keep j (by
    simp only [keyWrites,writes,Finset.mem_insert,Finset.mem_singleton,not_or,show ctl = 256 from rfl]; omega)
  obtain ⟨z,k,run,bnd,frame,result⟩ := loop c r B x u p 0 (reg.preserve keep (by decide))
    (fun i => ⟨(kept _ (by omega)).trans (row i).num,(kept _ (by omega)).trans (row i).den⟩)
    state.1 state.2.2 state.2.1 high room (by simpa using cap) size wide
  exact ⟨_,_,(Steps.block _ safe).seq (run.seq (Steps.skip w z)),by change 3+(k+0) ≤ _; omega,
    keep.trans frame,by simpa using result⟩

private theorem dropLeft {m p xs ys} (h : Frame.Stored m p (xs ++ ys)) : Frame.Stored m (p+xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc,h (xs.length+i) (by simp; omega),List.getElem_append_right (by omega)]
  simp

private theorem takeLeft {m p xs ys} (h : Frame.Stored m p (xs ++ ys)) : Frame.Stored m p xs := by
  intro i hi
  rw [h i (by simp; omega),List.getElem_append_left hi]

private theorem vectorWords {n} (x : Vec n) : (wordsV x).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem row_of_words {n m p} (x : Vec n) (raw : Frame.Stored m p (wordsV x)) : Row m p x := by
  induction n generalizing p with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have eqn : wordsV x = wordsQ (x 0) ++ wordsV (Fin.tail x) := by simp [wordsV,List.ofFn_succ,Fin.tail]
    rw [eqn] at raw
    have head := takeLeft raw
    have sub : Row m (p+2) (Fin.tail x) := ih (Fin.tail x) (dropLeft raw)
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [wordsQ] using (show Cell m p (x 0) from
        ⟨by simpa [wordsQ] using head 0 (by simp [wordsQ]),head 1 (by simp [wordsQ])⟩)
    · simpa [Fin.tail,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sub k

theorem occurrence_rows {n m p} (xs : List (Vec n)) (stored : Frame.Stored m p (xs.flatMap wordsV)) :
    ∀ i : Fin xs.length, Row m (p+2*n*i.val) xs[i.val] := by
  induction xs generalizing p with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    rw [List.flatMap_cons] at stored
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using row_of_words x (takeLeft stored)
    · have tail := ih (dropLeft stored) k
      rw [vectorWords] at tail
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail

theorem packet_rows {a : Input} {w m d j xs ys}
    (packet : PacketData w (Request.payload (.merge (a := a) d j xs ys)) m) :
    (∀ i : Fin xs.length, Row m (Empty.leftAddr w a.n+1+2*a.n*i.val) xs[i.val]) ∧
    (∀ i : Fin ys.length, Row m (Empty.rightAddr w a.n xs.length+1+2*a.n*i.val) ys[i.val]) := by
  let h := wordsB a.B ++ gridWords d ++ [(j : ℤ)]
  have basis (b : RationalBasis a.n) : (wordsB b).length = 1+2*a.n*a.n := by
    simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,vectorWords,Nat.mul_comm,Nat.add_comm]
  have head : w.ptr+1+h.length = Empty.leftAddr w a.n := by
    simp [h,Empty.leftAddr,Empty.leftIndex,gridWords,gammaWords,wordsQ,basis]
    ring
  have raw : Frame.Stored m (w.ptr+1) ((h ++ listWords xs) ++ listWords ys) := packet.word
  have leftData : Frame.Stored m (w.ptr+1+h.length+1) (xs.flatMap wordsV) :=
    dropLeft (xs := [(xs.length : ℤ)]) (dropLeft (takeLeft raw))
  have rightData : Frame.Stored m (w.ptr+1+(h++listWords xs).length+1) (ys.flatMap wordsV) :=
    dropLeft (xs := [(ys.length : ℤ)]) (dropLeft raw)
  rw [head] at leftData
  have r : w.ptr+1+(h++listWords xs).length = Empty.rightAddr w a.n xs.length := by
    simp only [List.length_append,listWords_length,← Nat.add_assoc,head]
    unfold Empty.rightAddr
    ring
  rw [r] at rightData
  exact ⟨occurrence_rows xs leftData,occurrence_rows ys rightData⟩

end LinftySVP.Layered.Main.Impl.Merge.Key
