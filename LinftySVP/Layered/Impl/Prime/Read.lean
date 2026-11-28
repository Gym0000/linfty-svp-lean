import LinftySVP.Layered.Impl.Prime.Input

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit
set_option maxHeartbeats 1600000

private def getNum : Text := .atom (.load 70 65)
private def getDen : Ops := [.add 65 65 3,.load 70 65,.mul 66 66 70]
private def nextPair : Ops := [.add 71 71 72,.mul 71 71 4,.add 7 7 71,.const 72 3,
  .add 7 7 72,.add 65 65 3,.sub 69 69 3]
private def scanPair : Text := sequence [getNum,sizeOf 70 71,block getDen,sizeOf 70 72,block nextPair]
private def scanCells : Finset ℕ := {7,38,65,66,69,70,71,72,256}

private structure Scan (p : ℕ) (qs : List ℚ) (ell : ℚ) (c D : ℕ) (m : Memory) : Prop where
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0
  ptr : m 65 = p
  count : m 69 = qs.length
  cost : m 7 = c
  den : m 66 = D
  tail : readWordsAt m p (pairs qs ++ wordsQ ell)

private theorem addrW {w : Window} (n : ℕ) (hi : n ≤ w.hi) : bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hi).trans (by simp [Window.env]; omega)

local macro "scan_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [getDen,nextPair,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right, ite_eq_left,
    Int.toNat_natCast,Nat.cast_add,Nat.cast_one, *] <;>
  (repeat' apply And.intro) <;> first | rfl | assumption | exact True.intro | omega | skip)

/-- The two physical size loops take signed numerator and positive denominator
from consecutive packet words. The product register need only be bounded by
the number of tagged bits already scanned. -/
private theorem scan_pair {w : Window} (S p : ℕ) (q : ℚ) (qs : List ℚ) (ell : ℚ)
    (c D : ℕ) (m : Memory) (h : Scan p (q::qs) ell c D m)
    (lo : 257 < p) (hi : p+2*(q::qs).length+2 ≤ w.hi) (Dsize : D.size ≤ c)
    (budget : c+scanCost (q::qs) ≤ S) (width : S ≤ (w.env 0).width) :
    ∃ u k, Steps w scanPair m u k ∧ k ≤ 40+5*pairCost q ∧ SameOutside scanCells m u ∧
      Scan (p+2) qs ell (c+pairCost q) (D*q.den) u := by
  have original := h.tail
  change readWordsAt m p (q.num :: (q.den : ℤ) :: (pairs qs ++ wordsQ ell)) at original
  obtain ⟨num,body⟩ := original.cons
  obtain ⟨den,tail⟩ := body.cons
  have bankRoom : 256 < w.hi := by omega
  have reg : ctl < w.hi := bankRoom
  have cap : c+pairCost q ≤ S := by simpa [scanCost] using (by
    simpa [scanCost,Nat.add_assoc] using budget : c+pairCost q+scanCost qs ≤ S) |>.trans' (Nat.le_add_right ..)
  have qn : bits q.num ≤ (w.env 0).width := by change q.num.natAbs.size ≤ _; dsimp [pairCost] at cap; omega
  have qd : bits (q.den : ℤ) ≤ (w.env 0).width := by change q.den.size ≤ _; dsimp [pairCost] at cap; omega
  have dw : addressBits D ≤ (w.env 0).width := by change D.size ≤ _; omega
  have dw' := addrW (w := w) 2 (by omega)
  have pw : addressBits p ≤ (w.env 0).width := addrW _ (by omega)
  have pw' : addressBits (p+1) ≤ (w.env 0).width := addrW _ (by omega)
  have ptr := h.ptr
  let a := m.update 70 q.num
  have nr : Steps w getNum m a 1 := by
    simpa [getNum,a,Named.Op.lower,bank,Op.eval,ptr,num] using (Steps.atom (w := w) (m := m) (.load 70 65)
      (by intro j; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ptr,pw,num,qn]; omega))
  have fa : SameOutside ({70}:Finset ℕ) m a := (SameOutside.refl _ m).update (by decide) _
  obtain ⟨b,i,si,bi,fb,ival⟩ := size_path (70:Reg) (71:Reg) (by decide) (by decide) (by decide) reg dw' a
    ((fa 5 (by decide)).trans h.zero) ((fa 3 (by decide)).trans h.one) ((fa 4 (by decide)).trans h.two)
    (by change bits (a 70) ≤ _; simpa [a] using qn)
  have rb : SameOutside ({38,70,71,256}:Finset ℕ) m b :=
    (fa.mono (by decide)).trans (fb.mono (by decide))
  have ib : b 71 = (q.num.natAbs.size : ℕ) := by simpa [a] using ival
  have ibound : i ≤ 5*q.num.natAbs.size+10 := by simpa [a] using bi
  let u := evalBlock getDen b
  have ptrB := (rb 65 (by decide)).trans ptr
  have oneB := (rb 3 (by decide)).trans h.one
  have denB := (rb 66 (by decide)).trans h.den
  have addr : ((p : ℤ)+1).toNat = p+1 := by omega
  have cellB : b (p+1) = q.den := (rb _ (by simp; omega)).trans den
  have wd : addressBits q.den ≤ (w.env 0).width := qd
  have ptr1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := pw'
  have w1 := addrW (w := w) 1 (by omega)
  have dr := Steps.block (m := b) (w := w) getDen (by scan_eval)
  have fu : SameOutside ({65,70,66}:Finset ℕ) b u :=
    evalBlock_frame (ops := getDen) (by simp [getDen,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have du : u 70 = q.den := by dsimp [u]; scan_eval
  have denominator : u 66 = ((D*q.den : ℕ) : ℤ) := by dsimp [u]; scan_eval
  have pointer : u 65 = ((p+1 : ℕ) : ℤ) := by dsimp [u]; scan_eval
  have kept : SameOutside ({38,65,66,70,71,256}:Finset ℕ) m u :=
    (rb.mono (by decide)).trans (fu.mono (by decide))
  obtain ⟨v,j,sj,bj,fv,jval⟩ := size_path (70:Reg) (72:Reg) (by decide) (by decide) (by decide) reg dw' u
    ((kept 5 (by decide)).trans h.zero) ((kept 3 (by decide)).trans h.one) ((kept 4 (by decide)).trans h.two)
    (by change bits (u 70) ≤ _; rw [du]; exact qd)
  have jv : v 72 = (q.den.size : ℕ) := by change v 72 = (((u 70).natAbs.size : ℕ) : ℤ) at jval; simpa [du] using jval
  have jbound : j ≤ 5*q.den.size+10 := by change j ≤ 5*(u 70).natAbs.size+10 at bj; simpa [du] using bj
  have keepv : SameOutside ({38,65,66,70,71,72,256}:Finset ℕ) m v :=
    (kept.mono (by decide)).trans (fv.mono (by decide))
  have iv := (fv 71 (by decide)).trans ((fu 71 (by decide)).trans ib)
  have get (a : ℕ) (ha : a ∉ ({38,65,66,70,71,72,256}:Finset ℕ)) := keepv a ha
  have one := (get 3 (by decide)).trans h.one
  have two := (get 4 (by decide)).trans h.two
  have amount := (get 7 (by decide)).trans h.cost
  have counter := (get 69 (by decide)).trans h.count
  have addrV := (fv 65 (by decide)).trans pointer
  have small (n : ℕ) (hn : n ≤ S) : bits (n : ℤ) ≤ (w.env 0).width :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))).trans (hn.trans width)
  have tmp1 := small q.num.natAbs.size (by unfold pairCost at cap; omega)
  have tmp2 := small q.den.size (by unfold pairCost at cap; omega)
  have add : bits ((q.num.natAbs.size : ℤ)+q.den.size) ≤ _ := small _ (by unfold pairCost at cap; omega)
  have twice : bits (((q.num.natAbs.size : ℤ)+q.den.size)*2) ≤ _ :=
    small ((q.num.natAbs.size+q.den.size)*2) (by unfold pairCost at cap; omega)
  have cost := small c (by omega)
  have intermediate : bits ((c : ℤ)+((q.num.natAbs.size : ℤ)+q.den.size)*2) ≤ _ :=
    small (c+(q.num.natAbs.size+q.den.size)*2) (by unfold pairCost at cap; omega)
  have w3 := addrW (w := w) 3 (by omega)
  have len := addrW (w := w) ((q::qs).length) (by omega)
  have len' : bits ((qs.length : ℤ)+1) ≤ (w.env 0).width := len
  let endm := evalBlock nextPair v
  have ed := Steps.block (w := w) (m := v) nextPair (by scan_eval)
  have fend : SameOutside ({7,65,69,71,72}:Finset ℕ) v endm :=
    evalBlock_frame (ops := nextPair) (by simp [nextPair,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have frame : SameOutside scanCells m endm := (keepv.mono (by decide)).trans (fend.mono (by decide))
  have shape : Scan (p+2) qs ell (c+pairCost q) (D*q.den) endm := by
    refine ⟨(frame 3 (by decide)).trans h.one,(frame 4 (by decide)).trans h.two,(frame 5 (by decide)).trans h.zero,
      ?_,?_,?_,(fend 66 (by decide)).trans ((fv 66 (by decide)).trans denominator),?_⟩
    · dsimp [endm]; scan_eval
    · dsimp [endm]; scan_eval
    · dsimp [endm,pairCost]; scan_eval
    · exact tail.keep frame (by omega) (by decide)
  refine ⟨endm,_,nr.seq (si.seq (dr.seq (sj.seq (ed.seq (Steps.skip w endm))))),?_,frame,shape⟩
  dsimp [pairCost,nextPair,getDen]; omega

private theorem scan_transfer {p qs ell c D m} (h : Scan p qs ell c D m) (lo : 257 < p) :
    Scan p qs ell c D (m.update ctl 1) := by
  obtain ⟨one,two,zero,ptr,count,cost,den,tail⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (solve | simp [show ctl = 256 from rfl,Finsupp.update_apply, *]) | skip
  exact tail.keep ((SameOutside.refl ({256}:Finset ℕ) m).update (by decide) 1) lo (by decide)

private theorem scan_loop {w : Window} (S p : ℕ) (qs : List ℚ) (ell : ℚ) (c D : ℕ) (m : Memory)
    (h : Scan p qs ell c D m) (lo : 257 < p) (hi : p+2*qs.length+2 ≤ w.hi) (Dsize : D.size ≤ c)
    (budget : c+scanCost qs ≤ S) (width : S ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 69 scanPair) m u k ∧ k ≤ 43*qs.length+5*scanCost qs+3 ∧
      SameOutside scanCells m u ∧ Scan (p+2*qs.length) [] ell (c+scanCost qs) (D*(qs.map Rat.den).prod) u := by
  induction qs generalizing p c D m with
  | nil =>
    have guard := h.count
    change m 69 = 0 at guard
    have run := Steps.whileDone (w := w) (r := (69 : Reg)) (m := m) (body := scanPair) (by change ¬0 < m 69; omega)
      (by change 256 < _; omega) (guard ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    exact ⟨_,3,run,by simp [scanCost],(SameOutside.refl scanCells m).update (a := ctl) (by decide) 1,
      by simpa [scanCost] using scan_transfer h lo⟩
  | cons q qs ih =>
    obtain ⟨z,j,path,bj,keep,mid⟩ := scan_pair S p q qs ell c D m h lo hi Dsize budget width
    have cost : scanCost (q::qs) = pairCost q + scanCost qs := by simp [scanCost]
    have ds := Implementation.addressBits_mul_le D q.den
    change (D*q.den).size ≤ D.size+q.den.size at ds
    have hD : (D*q.den).size ≤ c+pairCost q := by unfold pairCost; omega
    have size : (q::qs).length = qs.length+1 := rfl
    have guard := h.count
    have step := scan_transfer mid (by omega)
    obtain ⟨v,k,rest,bk,frame,out⟩ := ih (p+2) (c+pairCost q) (D*q.den) _ step (by omega)
      (by omega) hD (by omega)
    have trace := Steps.whileMore (r := (69 : Reg)) (m := m) (by change 0 < m 69; rw [guard]; simp)
      (by change 256 < _; omega) (guard ▸ addrW _ (by omega)) path rest
    refine ⟨v,_,trace,by omega,(keep.update (by decide) 1).trans frame,?_⟩
    rw [cost,size,List.map_cons,List.prod_cons]
    simpa only [Nat.add_assoc,Nat.mul_assoc,show p+2+2*qs.length = p+2*(qs.length+1) by omega] using out

private def startOps : Ops := [.const 3 1,.const 4 2,.const 5 0,.add 65 0 3,.load 6 65,.mul 64 6 6,
  .add 65 65 3,.add 69 64 5,.const 66 1]
private def sizeStart : Ops := [.const 70 4,.mul 7 7 70,.add 7 7 4]
private def scaleRead : Ops := [.load 67 65,.add 65 65 3,.load 68 65]
def readCells : Finset ℕ := scanCells ∪ {3,4,5,6,64,67,68}

/-- Values exported by the physical packet scan. The product D is computed
on the same pass that reconstructs the exact original bit length S. -/
structure ReadResult (a : Input) (ell : ℚ) (u : Memory) : Prop where
  one : u 3 = 1
  two : u 4 = 2
  zero : u 5 = 0
  dim : u 6 = a.n
  inputSize : u 7 = a.S
  dimSq : u 64 = a.n*a.n
  product : u 66 = denominator a.B
  scaleNum : u 67 = ell.num
  scaleDen : u 68 = ell.den

private theorem product_entries (a : Input) : ((entries a.B).map Rat.den).prod = denominator a.B := by
  simp [entries,denominator,List.map_flatten,List.map_ofFn,List.prod_flatten,List.prod_ofFn,Function.comp_def]

private theorem start_path {w : Window} (a : Input) (ell : ℚ) (m : Memory) (raw : Original a ell w m)
    (sw : a.S ≤ (w.env 0).width) :
    ∃ u k, Steps w (sequence [block startOps,sizeOf 6 7,block sizeStart]) m u k ∧
      k ≤ 22+5*a.n.size ∧ SameOutside readCells m u ∧
      Scan (w.ptr+2) (entries a.B) ell (4*a.n.size+2) 1 u ∧ u 6 = a.n ∧ u 64 = a.n*a.n := by
  let t := evalBlock startOps m
  have above := w.above; have room := raw.capacity
  have base := raw.packet.base; have dim := raw.n
  have len := scan_cost_eq a
  have w0 := addrW (w := w) 0 (by omega)
  have w1 := addrW (w := w) 1 (by omega)
  have w2 := addrW (w := w) 2 (by omega)
  have w4 := addrW (w := w) 4 (by omega)
  have wptr : addressBits w.ptr ≤ (w.env 0).width := addrW _ (by omega)
  have wptr1 : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := addrW (w.ptr+1) (by omega)
  have addr1 : ((w.ptr : ℤ)+1).toNat = w.ptr+1 := by omega
  have wn : addressBits a.n ≤ (w.env 0).width := by change a.n.size ≤ _; omega
  have wsqr : bits ((a.n : ℤ)*a.n) ≤ (w.env 0).width := addrW (a.n*a.n) (by omega)
  have run := Steps.block (w := w) (m := m) startOps (by unfold startOps; scan_eval)
  let touched : Finset ℕ := {3,4,5,6,64,65,69,66}
  have keep : SameOutside touched m t := evalBlock_frame (ops := startOps)
    (by simp [touched,writesIn,startOps,Named.Op.lower,bank,Op.writeAddress])
  have vals : t 3=1 ∧ t 4=2 ∧ t 5=0 ∧ t 6=a.n ∧ t 64=↑(a.n*a.n) ∧
      t 65=↑(w.ptr+2) ∧ t 69=↑(a.n*a.n) ∧ t 66=1 := by
    dsimp [t,startOps]; scan_eval
  obtain ⟨one,two,zero,n,sq,ptr,count,D⟩ := vals
  obtain ⟨v,j,digits,bj,frame,bitsN⟩ := size_path (6:Reg) (7:Reg) (by decide) (by decide) (by decide)
    (by change 256 < _; omega) w2 t zero one two (by change bits (t 6) ≤ _; rw [n]; exact wn)
  change v 7 = (((t 6).natAbs.size : ℕ) : ℤ) at bitsN
  change j ≤ 5*(t 6).natAbs.size+10 at bj
  simp only [n,Int.natAbs_natCast] at bitsN bj
  have vtwo := (frame 4 (by decide)).trans two
  have small : bits (a.n.size : ℤ) ≤ (w.env 0).width :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.n.size))).trans wn
  have word4 : bits ((a.n.size : ℤ)*4) ≤ (w.env 0).width := by
    change (a.n.size*4).size ≤ _
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  let u := evalBlock sizeStart v
  have start := Steps.block (w := w) (m := v) sizeStart (by unfold sizeStart; scan_eval)
  have endFrame : SameOutside ({7,70}:Finset ℕ) v u := evalBlock_frame (ops := sizeStart)
    (by simp [sizeStart,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have same : SameOutside readCells m u :=
    ((keep.mono (by decide)).trans (frame.mono (by decide))).trans (endFrame.mono (by decide))
  have tailFrame : SameOutside ({7,38,70,256}:Finset ℕ) t u :=
    (frame.mono (by decide)).trans (endFrame.mono (by decide))
  have rawData := raw.body.keep same (by omega) (by decide : readCells ⊆ Finset.range 258)
  refine ⟨u,_,run.seq (digits.seq (start.seq (Steps.skip w u))),by change 9+(j+(3+0)) ≤ _; omega,same,?_,
    (tailFrame 6 (by decide)).trans n,(tailFrame 64 (by decide)).trans sq⟩
  refine ⟨(tailFrame 3 (by decide)).trans one,(tailFrame 4 (by decide)).trans two,
    (tailFrame 5 (by decide)).trans zero,(tailFrame 65 (by decide)).trans ptr,?_,?_,
    (tailFrame 66 (by decide)).trans D,rawData⟩
  · rw [entries_length]; exact (tailFrame 69 (by decide)).trans count
  · dsimp [u,sizeStart]; scan_eval

private theorem same_fragment {w s t m u k} (h : Steps w s m u k)
    (frag : ∀ pc, fragment ctl (lowered s) pc = fragment ctl (lowered t) pc) : Steps w t m u k := by
  have size := congrArg List.length (frag 0)
  simp only [fragment_length] at size
  intro x hx
  obtain ⟨z,val,pc,live,span⟩ := h x hx
  exact ⟨z,val,pc.trans (congrArg (x.pc+·) size),live,fun prog on placed L lim =>
    span prog on (by rwa [frag]) L (by rwa [size])⟩

private theorem five (a b c d e : Text) (pc : ℕ) :
    fragment ctl (lowered (.seq (sequence [a,b,c]) (.seq d e))) pc =
    fragment ctl (lowered (sequence [a,b,c,d,e])) pc := by
  have nil (j : ℕ) : fragment ctl .skip j = [] := rfl
  simp [sequence,Named.Stmt.lower,fragment_seq,Stmt.size,nil,List.append_assoc,Nat.add_assoc]

private theorem scale_path (w : Window) (p : ℕ) (ell : ℚ) (v : Memory)
    (hi : p+1 < w.hi) (lo : 257 < p) (ptr : v 65 = p) (one : v 3 = 1)
    (num : v p = ell.num) (den : v (p+1) = ell.den) (wn : bits ell.num ≤ (w.env 0).width)
    (wd : addressBits ell.den ≤ (w.env 0).width) :
    let u := evalBlock scaleRead v
    Steps w (block scaleRead) v u 3 ∧ SameOutside ({65,67,68}:Finset ℕ) v u ∧
      u 67 = ell.num ∧ u 68 = ell.den := by
  have ad : ((p : ℤ)+1).toNat = p+1 := by omega
  have w1 := addrW (w := w) 1 (by omega)
  have pw : addressBits p ≤ (w.env 0).width := addrW (w := w) p (by omega)
  have pw' : bits ((p : ℤ)+1) ≤ (w.env 0).width := addrW (w := w) (p+1) hi.le
  refine ⟨Steps.block _ (by unfold scaleRead; scan_eval),evalBlock_frame (ops := scaleRead) (by
    simp [scaleRead,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩ <;> unfold scaleRead <;> scan_eval

theorem read_path {a : Input} {ell : ℚ} {w : Window} (m : Memory)
    (pre : holds ((Request.prime (a := a) ell).input w) m) (words : (Request.prime (a := a) ell).widthOK) :
    ∃ u k, Steps w readPacket m u k ∧ k ≤ 50*(a.S+a.n*a.n+1) ∧
      SameOutside readCells m u ∧ ReadResult a ell u := by
  have raw := original_input a ell w m pre
  have fit := pre.choose_spec.1
  have wc := fit.2
  have pB := payload_fits_word a
  have sw : a.S ≤ (w.env 0).width := by
    have small : a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
    change _ ≤ w.width+addressBits (max w.hi 0)+2; omega
  have ew (z : ℤ) (hz : z ∈ wordsQ ell) : bits z ≤ (w.env 0).width := by
    have wd := words z (List.mem_append_right (wordsB a.B) hz)
    change _ ≤ w.width+addressBits (max w.hi 0)+2; omega
  have above := w.above
  have room := raw.capacity
  have len := scan_cost_eq a
  have size := entries_length a.B
  obtain ⟨t,i,head,bi,k₀,s₀,n,nn⟩ := start_path a ell m raw sw
  obtain ⟨v,j,loop,bj,k₁,out⟩ := scan_loop a.S (w.ptr+2) (entries a.B) ell (4*a.n.size+2) 1 t s₀
    (by omega) (by omega) (by change 1 ≤ _; omega) len.le sw
  let p := w.ptr+2+2*(entries a.B).length
  have vals : readWordsAt v p [ell.num,(ell.den : ℤ)] := out.tail
  have den := vals.cons.2.cons.1
  have one := out.one
  have upper : p+1 < w.hi := by dsimp [p]; omega
  have lower : 257 < p := by dsimp [p]; omega
  let u := evalBlock scaleRead v
  obtain ⟨endRun,k₂,ellNum,ellDen⟩ := scale_path w p ell v upper lower out.ptr one vals.cons.1 den
    (ew ell.num (by simp [wordsQ])) (ew ell.den (by simp [wordsQ]))
  have keep := (k₀.trans (k₁.mono (by decide : scanCells ⊆ readCells))).trans (k₂.mono (by decide : _ ⊆ readCells))
  have path := same_fragment (head.seq (loop.seq endRun))
    (t := readPacket) (five (block startOps) (sizeOf 6 7) (block sizeStart) (.whilePos 69 scanPair) (block scaleRead))
  refine ⟨u,_,path,by change i+(j+3) ≤ _; omega,keep,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (k₂ 3 (by decide)).trans out.one
  · exact (k₂ 4 (by decide)).trans out.two
  · exact (k₂ 5 (by decide)).trans out.zero
  · exact (k₂ 6 (by decide)).trans ((k₁ 6 (by decide)).trans n)
  · exact (k₂ 7 (by decide)).trans (by simpa only [len] using out.cost)
  · exact (k₂ 64 (by decide)).trans ((k₁ 64 (by decide)).trans nn)
  · exact (k₂ 66 (by decide)).trans (by simpa only [Nat.one_mul,product_entries] using out.den)
  · exact ellNum
  · exact ellDen

end LinftySVP.Layered.Main.Impl.Prime.Prepare
