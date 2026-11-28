import LinftySVP.Layered.Impl.Preprocess.Frame

/-! Restore the parent break, then copy the selected basis into the original
Gamma record. The child is reclaimed by the final parent packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit

namespace Call
variable (x : Call)

def prefixWords : List ℤ :=
  (wordsB x.a.B ++ wordsQ x.ell) ++ (x.g.p : ℤ) :: List.ofFn (fun i => (x.g.u i : ℤ))

def withMatrix (A : RationalBasis x.a.n) : List ℤ := x.prefixWords ++ wordsB A

theorem prefix_length : x.w.ptr+1+x.prefixWords.length = x.basisPtr := by
  simp only [prefixWords,basisPtr,gammaPtr,ellPtr,x.matrix_length,wordsQ,List.length_append,
    List.length_cons,List.length_nil,List.length_ofFn]
  omega

theorem with_matrix_eq (A : RationalBasis x.a.n) :
    x.withMatrix A = wordsB x.a.B ++ wordsQ x.ell ++ gammaWords {x.g with basis := A} := by
  simp [withMatrix,prefixWords,gammaWords,List.append_assoc]

theorem payload_eq : x.request.payload = x.withMatrix x.g.basis := by
  simp [withMatrix,prefixWords,Request.payload,gammaWords,List.append_assoc]

theorem with_matrix_length (A : RationalBasis x.a.n) : (x.withMatrix A).length = x.request.payload.length := by
  rw [x.payload_eq]
  simp only [withMatrix,List.length_append,x.matrix_length]

def returnedCall (A : RationalBasis x.a.n) : Call := ⟨x.a,x.w,x.ell,{x.g with basis := A}⟩

theorem returned_payload (A : RationalBasis x.a.n) : (x.returnedCall A).request.payload = x.withMatrix A :=
  (x.with_matrix_eq A).symm

theorem returned_length (A : RationalBasis x.a.n) :
    (x.returnedCall A).request.payload.length = x.request.payload.length := by
  rw [x.returned_payload,x.with_matrix_length]

theorem matrix_reads {m : Memory} {A : RationalBasis x.a.n} (h : Read m (x.w.ptr+1) (x.withMatrix A)) :
    Read m (x.w.ptr+1) x.prefixWords ∧ Read m x.basisPtr (wordsB A) := by
  simpa only [withMatrix,x.prefix_length] using (read_append.mp h)

end Call

private def recoverChild : Ops := [.const 9 1,.load 11 0,.add 27 0 11,.add 27 27 9,.load 7 27]
private def childCopy : Ops := [.add 30 7 9,.load 32 7,.sub 31 27 32,.store 1 27,.const 3 1]
private def receiveSetup : Text := .seq (block recoverChild) (block childCopy)

def receive : Text := .seq receiveSetup copyWords

theorem read_word_bound (a : Input) {r : Reduction} (spec : ReductionSpec r)
    {A : RationalBasis a.n} (hv : ValidInput A) (hw : WordBound a (wordsB A)) {z : ℤ}
    (hz : z ∈ wordsB (r.select A)) : bits z ≤ reductionBits a := by
  rcases List.mem_cons.mp hz with rfl | h
  · have hd : a.n ≤ widthBase a := by unfold widthBase; omega
    have b : widthBase a ≤ widthBase a^3 := Nat.le_self_pow (by decide) _
    have k := (Nat.size_le.mpr Nat.lt_two_pow_self : a.n.size ≤ a.n).trans (hd.trans b)
    exact k.trans (Nat.le_mul_of_pos_left _ (by decide))
  · obtain ⟨xs,rx,hx⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rx
    obtain ⟨ys,ry,hy⟩ := List.mem_flatten.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ry
    exact reduction_word a spec hv hw i j hy

theorem reduction_fits (a : Input) : reductionBits a ≤ stdWidth a := by
  have hx : 1 ≤ widthBase a := by unfold widthBase; omega
  exact (Nat.mul_le_mul (by decide : 60 ≤ 100) (Nat.pow_le_pow_right hx (by decide)))

structure Received (x : Call) (A : RationalBasis x.a.n) (m : Memory) : Prop where
  packet : PacketData x.w (x.withMatrix A) m
  flag : m 3 = 1

private theorem recover_run {w : Window} {m : Memory} {ptr len saved child : ℕ}
    (above : 257 < ptr) (lo : ptr+len+1 = saved) (order : saved < child) (cap : child ≤ w.hi)
    (base : m 0 = ptr) (lenWord : m ptr = len) (savedWord : m saved = child) :
    let u := evalBlock recoverChild m
    Steps w (block recoverChild) m u 5 ∧ SameOutside {7,9,11,27} m u ∧
      u 9 = 1 ∧ u 27 = saved ∧ u 7 = child := by
  let u := evalBlock recoverChild m
  have word (i : ℕ) (hi : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := addrWord w hi
  have b := word len (by omega)
  have d := word (ptr+len) (by omega)
  have c := word saved (by omega)
  have endw := word child cap
  have w1 : bits 1 ≤ (w.env 0).width := word 1 (by omega)
  have add₁ : (ptr : ℤ)+(len : ℤ) = ((ptr+len : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have add₂ : ((ptr+len : ℕ) : ℤ)+1 = (saved : ℤ) := by omega
  have farP (i : ℕ) (hi : i≤257) : ptr ≠ i := by omega
  have farS (i : ℕ) (hi : i≤257) : saved ≠ i := by omega
  have safe : safeBlock w recoverChild m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,recoverChild,safeBlock,safeOp,
      Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
      base,lenWord,savedWord,add₁,add₂,farP,farS,(word ptr (by omega)),b,c,d,w1,endw] <;> omega
  have owned : writesIn {7,9,11,27} recoverChild m := by
    simp [recoverChild,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame owned,?_,?_,?_⟩
  all_goals
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,u,recoverChild,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,base,lenWord,savedWord,add₁,add₂,farP,farS]

private theorem child_copy_run {w : Window} {m : Memory} {p c k d : ℕ}
    (above : 257 < p) (order : p< c) (cap : c+k+1 ≤ w.hi) (dst : d+k=p)
    (mp : m 27 = p) (mc : m 7 = c) (mk : m c = k) (one : m 9 = 1) (br : m 1 = 257) :
    let u := evalBlock childCopy m
    Steps w (block childCopy) m u 5 ∧ SameOutside {30,31,32,257,3} m u ∧
      Cursor u (c+1) d k ∧ u 3 = 1 ∧ u 257 = p := by
  have word (i : ℕ) (hi : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := addrWord w hi
  have kind := word k (by omega)
  have child := word c (by omega)
  have ptr := word p (by omega)
  have wt : bits 257 ≤ (w.env 0).width := word 257 (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := word 1 (by omega)
  have inc : (c : ℤ)+1 = ((c+1 : ℕ) : ℤ) := by omega
  have sub : (p : ℤ)-k = (d : ℤ) := by omega
  have far (i : ℕ) (h : i≤257) : c ≠ i := by omega
  have safe : safeBlock w childCopy m := by
    simp (disch := omega) [childCopy,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,mp,mc,mk,one,br,far,kind,child,ptr,wt,w1]
    <;> omega
  have written : writesIn {30,31,32,257,3} childCopy m := by
    simp [childCopy,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,br]
  refine ⟨Steps.block _ safe,evalBlock_frame written,⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,childCopy,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,mp,mc,mk,one,br,far,inc,sub]

private theorem receive_ops_run (x : Call) {A : RationalBasis x.a.n} {m : Memory} (h : x.Readback A m)
    (fits : x.Fits) :
    let u := evalBlock childCopy (evalBlock recoverChild m)
    Steps x.w receiveSetup m u 10 ∧
      SameOutside (footprint x.w) m u ∧ Cursor u (x.child.ptr+1) x.basisPtr x.matrixLen ∧
      Read u (x.child.ptr+1) (wordsB A) ∧
      (∀ v, SameOutside (copyCells x.basisPtr x.matrixLen) u v →
        Read v x.basisPtr (wordsB A) → Received x A v) := by
  let ptr := x.w.ptr
  let len := x.request.payload.length
  let p := x.spill
  let c := x.child.ptr
  let k := x.matrixLen
  let dst := x.basisPtr
  have room := (x.space fits).2.2
  have hc : p+2 ≤ c := (x.space fits).2.1
  have base : m 0 = ptr := h.parent
  have len_eq : ptr+len+1=p := rfl
  have above : 257 < ptr := x.w.above
  have cs : m c = k := by
    have head := h.packet.head
    change (m.update 0 c) c = ((wordsB A).length : ℤ) at head
    rw [Finsupp.update_apply,ite_eq_right (by omega),x.matrix_length] at head
    exact head
  have a0 := (read_cons.mp h.words).1
  have hsave : m p = c := h.savedPtr
  have m1 : m 1 = 257 := by
    have eq := h.packet.brkReg
    rw [Finsupp.update_apply,ite_eq_right (by decide : (1:ℕ) ≠ 0)] at eq
    exact eq
  have m2 : m 2 = x.w.hi := by
    have eq := h.packet.top
    rw [Finsupp.update_apply,ite_eq_right (by decide : (2:ℕ) ≠ 0),x.child_hi] at eq
    exact eq
  have words : Read m (c+1) (wordsB A) := by
    intro i hi
    have v := h.packet.word i hi
    change (m.update 0 c) (c+1+i) = _ at v
    rwa [Finsupp.update_apply,ite_eq_right (by omega)] at v
  let t := evalBlock recoverChild m
  obtain ⟨recover,part,one,pt,ct⟩ := recover_run (w := x.w) above len_eq (by omega) (by omega) base a0 hsave
  have kt : t c = k := (part c (by simp; omega)).trans cs
  have bt : t 1 = 257 := (part 1 (by decide)).trans m1
  let u := evalBlock childCopy t
  obtain ⟨setup,other,cur,flag,brk⟩ := child_copy_run (w := x.w)
    (by omega) (by omega) (by omega) x.spill_end pt ct kt one bt
  have frame : SameOutside (insert 257 scanRegs) m u :=
    (part.mono (by decide)).trans (other.mono (by decide))
  have inside : insert 257 scanRegs ⊆ footprint x.w := by
    rw [Finset.insert_subset_iff]
    exact ⟨bank_owned _ (by decide),scan_owned _⟩
  have dataKeep (i : ℕ) (hi : 257 < i) : u i = m i := frame i (by simp [scanRegs]; omega)
  refine ⟨recover.seq setup,frame.mono inside,cur,words.congr (fun i _ => dataKeep _ (by omega)),?_⟩
  intro v kept mat
  have keepReg (i : ℕ) (lo : i≤3 ∨ i=257) : v i = u i := kept i (by
    have aboveDst : 257 < dst := by unfold dst Call.basisPtr Call.gammaPtr Call.ellPtr; omega
    simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]
    omega)
  have originalPrefix := (x.matrix_reads (show Read m (x.w.ptr+1) (x.withMatrix x.g.basis) from
    x.payload_eq ▸ (read_cons.mp h.words).2)).1
  have fixed (i : ℕ) (b : ptr ≤ i) (l : i<dst) : v i = m i :=
    (kept i (by simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega)).trans (dataKeep _ (by omega))
  have bound := x.prefix_length
  have lower : ptr < dst := by unfold dst Call.basisPtr Call.gammaPtr Call.ellPtr; omega
  have preWords : Read v (x.w.ptr+1) x.prefixWords := originalPrefix.congr (fun i hi => fixed _ (by omega) (by omega))
  have newWords : Read v (x.w.ptr+1) (x.withMatrix A) :=
    read_append.mpr ⟨preWords,by rw [bound]; exact mat⟩
  have len' := x.with_matrix_length A
  refine ⟨⟨(keepReg 0 (by omega)).trans ((frame 0 (by decide)).trans base),
    (keepReg 1 (by omega)).trans ((frame 1 (by decide)).trans m1),
    (keepReg 2 (by omega)).trans ((frame 2 (by decide)).trans m2),?_,?_,?_,newWords⟩,
    (keepReg 3 (by omega)).trans flag⟩
  · rw [len']; exact (keepReg 257 (by omega)).trans brk
  · rw [len']; omega
  · rw [len']; exact (fixed ptr le_rfl lower).trans a0

theorem receive_run (x : Call) {r : Reduction} (spec : ReductionSpec r) (avail : callable r x.request x.w)
    {m : Memory} (h : x.Readback (r.select x.g.basis) m) (fits : x.Fits) :
    ∃ u k, Steps x.w receive m u k ∧ k ≤ 8*x.matrixLen+13 ∧
      SameOutside (footprint x.w) m u ∧ Received x (r.select x.g.basis) u := by
  let A := r.select x.g.basis
  let t := evalBlock childCopy (evalBlock recoverChild m)
  obtain ⟨start,keep,cur,orig,done⟩ := receive_ops_run x h fits
  have len : (wordsB A).length = x.matrixLen := x.matrix_length _
  have wb : ∀ z ∈ wordsB A, bits z ≤ (x.w.env 0).width := by
    intro z hz
    exact smallWord x.w (((read_word_bound x.a spec (valid_of_reachable avail.2.1.2)
      (x.basis_bound avail) hz).trans (reduction_fits x.a)).trans fits.2)
  have sp := x.spill_end
  have fr := x.space fits
  have above := x.w.above
  have near : x.w.ptr < x.basisPtr := by unfold Call.basisPtr Call.gammaPtr Call.ellPtr; omega
  obtain ⟨u,loop,post,mat⟩ := copy_run _ wb (len.symm ▸ cur) orig
    (by omega) (by omega) (by omega) (by omega) (by left; omega)
  have owned : copyCells x.basisPtr (wordsB A).length ⊆ footprint x.w := by
    intro i hi
    rcases Finset.mem_union.mp hi with hr | hs
    · exact scan_owned _ ((by decide : copyRegs ⊆ scanRegs) hr)
    · obtain ⟨l,h⟩ := Finset.mem_Ico.mp hs
      exact cell_owned _ (by omega) (by omega)
  refine ⟨u,_,start.seq loop,?_,keep.trans (post.mono owned),done _ (len ▸ post) mat⟩
  omega

end LinftySVP.Layered.Main.Impl.Preprocess
