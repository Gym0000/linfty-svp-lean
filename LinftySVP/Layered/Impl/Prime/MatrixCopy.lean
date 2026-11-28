import LinftySVP.Layered.Impl.Prime.Read

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def scaled (D : ℕ) (q : ℚ) : ℤ := q.num * (↑(D/q.den : ℕ) : ℤ)
private def copyBody : Ops := [.load 72 65,.add 65 65 3,.load 73 65,.add 65 65 3,
  .ediv 73 66 73,.mul 72 72 73,.store 70 72,.store 71 72,.add 70 70 3,.add 71 71 3,.sub 69 69 3]

private def copyRegs : Finset ℕ := {65,69,70,71,72,73,256}
private def targetCells (A F n : ℕ) : Finset ℕ := copyRegs ∪ (cellRange A n ∪ cellRange F n)
private def stepCells (A F : ℕ) : Finset ℕ := copyRegs ∪ {A,F}

private structure Cursor (D ptr A F n : ℕ) (m : Memory) : Prop where
  one : m 3 = 1
  den : m 66 = D
  src : m 65 = ptr
  first : m 70 = A
  second : m 71 = F
  count : m 69 = n

private theorem addr_word {w : Window} (i : ℕ) (hi : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hi).trans (by simp [Window.env]; omega)

private theorem prod_bits (qs : List ℚ) :
    (qs.map Rat.den).prod.size ≤ 1+scanCost qs := by
  induction qs with
  | nil => simp [scanCost]
  | cons h t ih =>
    have b := Implementation.addressBits_mul_le h.den (t.map Rat.den).prod
    change (h.den*(t.map Rat.den).prod).size ≤ h.den.size+(t.map Rat.den).prod.size at b
    have eqn : scanCost (h::t) = pairCost h + scanCost t := by simp [scanCost]
    simp only [List.map_cons,List.prod_cons,eqn,pairCost]; omega

theorem integer_widths {a : Input} {w : Window} (width : stdWidth a ≤ w.width) :
    bits (denominator a.B : ℤ) ≤ (w.env 0).width ∧
    ∀ q ∈ entries a.B, bits q.num ≤ (w.env 0).width ∧ bits (q.den : ℤ) ≤ (w.env 0).width ∧
      bits (scaled (denominator a.B) q) ≤ (w.env 0).width := by
  have den : (denominator a.B).size ≤ 1+scanCost (entries a.B) := by
    have e : ((entries a.B).map Rat.den).prod = denominator a.B := by
      simp [entries,denominator,List.map_flatten,List.map_ofFn,List.prod_flatten,List.prod_ofFn,Function.comp_def]
    rw [← e]; exact prod_bits _
  have budget := scan_cost_eq a
  have scale : 2*a.S+3 ≤ stdWidth a := by
    have inc := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
    unfold stdWidth; omega
  have W : 2*a.S+3 ≤ (w.env 0).width := scale.trans (width.trans (by simp [Window.env]; omega))
  refine ⟨by change (denominator a.B).size ≤ _; omega,?_⟩
  intro q hq
  have item : pairCost q ≤ scanCost (entries a.B) :=
    List.single_le_sum (fun z _ => Nat.zero_le z) (pairCost q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
  unfold pairCost at item
  refine ⟨by change q.num.natAbs.size ≤ _; omega,by change q.den.size ≤ _; omega,?_⟩
  have mul := Implementation.addressBits_mul_le q.num.natAbs (denominator a.B/q.den)
  have div := Nat.size_le_size (Nat.div_le_self (denominator a.B) q.den)
  change (q.num.natAbs*(denominator a.B/q.den)).size ≤ q.num.natAbs.size+(denominator a.B/q.den).size at mul
  change (q.num*↑(denominator a.B/q.den)).natAbs.size ≤ _
  rw [Int.natAbs_mul,Int.natAbs_natCast]; omega


local macro "copy_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [copyBody,evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bank,Op.writeAddress,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right,Int.toNat_natCast,
    Nat.cast_add,Nat.cast_one,Int.add_assoc, *] <;>
  (repeat' apply And.intro) <;> first | rfl | assumption | trivial | omega | skip)

set_option maxHeartbeats 2600000 in
private theorem copy_step {w : Window} (D ptr A F n : ℕ) (q : ℚ) (m : Memory)
    (h : Cursor D ptr A F (n+1) m) (lo : 257 < ptr) (ordered : ptr+1 < A) (separate : A < F) (hi : F < w.hi)
    (num : m ptr = q.num) (den : m (ptr+1) = q.den) (nle : n+1 ≤ w.hi)
    (wd : bits (D : ℤ) ≤ (w.env 0).width) (nw : bits q.num ≤ (w.env 0).width)
    (dw : bits (q.den : ℤ) ≤ (w.env 0).width) (sw : bits (scaled D q) ≤ (w.env 0).width) :
    let u := evalBlock copyBody m
    Steps w (block copyBody) m u 11 ∧ SameOutside (stepCells A F) m u ∧
      Cursor D (ptr+2) (A+1) (F+1) n u ∧ u A = scaled D q ∧ u F = scaled D q := by
  obtain ⟨one,denom,src,first,second,count⟩ := h
  have pW := addr_word (w := w) ptr (by omega)
  have p1W : bits ((ptr : ℤ)+1) ≤ _ := addr_word (w := w) (ptr+1) (by omega)
  have firstW := addr_word (w := w) A (by omega); have secondW := addr_word (w := w) F (by omega)
  have numW : bits ((n : ℤ)+1) ≤ _ := addr_word (w := w) (n+1) nle
  have oneW := addr_word (w := w) 1 (by omega)
  have divW : bits ((D : ℤ)/(q.den : ℤ)) ≤ _ := (cast_bits_le (Nat.div_le_self D q.den)).trans wd
  have prodW : bits (q.num * ((D : ℤ)/(q.den : ℤ))) ≤ (w.env 0).width := sw
  have pD : addressBits D ≤ _ := wd; have qD : addressBits q.den ≤ _ := dw
  have pw : addressBits ptr ≤ _ := pW; have aw : addressBits A ≤ _ := firstW
  have fw : addressBits F ≤ _ := secondW
  have safe : safeBlock w copyBody m := by copy_eval
  have write : writesIn (stepCells A F) copyBody m := by
    unfold stepCells copyRegs; copy_eval <;> simp
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_,?_,?_⟩
  all_goals
    clear safe write divW prodW pD qD pw aw fw pW p1W firstW secondW numW oneW wd nw dw sw nle
    first | constructor | skip
  all_goals
    simp (config := {failIfUnchanged := false}) (disch := omega) [scaled,copyBody,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,one,denom,src,first,second,count,num,den,(by omega)] <;>
      simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right,
        Int.toNat_natCast,Int.add_assoc,ite_true,ite_false, *] <;> try omega

private theorem cursor_transfer {D ptr A F n m} (h : Cursor D ptr A F n m) :
    Cursor D ptr A F n (m.update ctl 1) := by
  obtain ⟨one,den,src,first,second,count⟩ := h
  constructor <;> simp [show ctl = 256 from rfl,Finsupp.update_apply, *]

private theorem prepend {m p z ls} (head : m p = z) (tail : readWordsAt m (p+1) ls) :
    readWordsAt m p (z::ls) := by
  intro i hi
  cases i with
  | zero => exact head
  | succ i =>
    have out := tail i (by simpa using hi)
    rw [show p+1+i = p+(i+1) by omega] at out
    exact out

private theorem copy_loop {w : Window} (D ptr A F : ℕ) (qs : List ℚ) (m : Memory)
    (h : Cursor D ptr A F qs.length m) (lo : 257 < ptr)
    (srcEnd : ptr+2*qs.length ≤ A) (firstEnd : A+qs.length ≤ F) (top : F+qs.length ≤ w.hi)
    (raw : readWordsAt m ptr (pairs qs)) (wd : bits (D : ℤ) ≤ (w.env 0).width)
    (words : ∀ q ∈ qs, bits q.num ≤ (w.env 0).width ∧ bits (q.den : ℤ) ≤ (w.env 0).width ∧
      bits (scaled D q) ≤ (w.env 0).width) :
    ∃ u, Steps w (.whilePos 69 (block copyBody)) m u (14*qs.length+3) ∧
      SameOutside (targetCells A F qs.length) m u ∧ readWordsAt u A (qs.map (scaled D)) ∧
      readWordsAt u F (qs.map (scaled D)) := by
  induction qs generalizing ptr A F m with
  | nil =>
    have guard : m 69 = 0 := h.count
    have run := Steps.whileDone (w := w) (r := (69:Reg)) (m := m) (body := block copyBody)
      (by change ¬0 < m 69; omega) (by change 256 < _; omega) (guard ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    exact ⟨_,by simpa using run,(SameOutside.refl _ m).update (a := ctl)
      (Finset.mem_union_left _ (by decide : ctl ∈ copyRegs)) 1,by simp [readWordsAt],by simp [readWordsAt]⟩
  | cons q qs ih =>
    have len : (q::qs).length = qs.length+1 := rfl
    change readWordsAt m ptr (q.num :: (q.den : ℤ) :: pairs qs) at raw
    obtain ⟨num,tail⟩ := raw.cons
    obtain ⟨den,more⟩ := tail.cons
    have well := words q (by simp)
    obtain ⟨step,keep,cursor,wordA,wordF⟩ := copy_step D ptr A F qs.length q m h lo (by omega) (by omega)
      (by omega) num den (by omega) wd well.1 well.2.1 well.2.2
    let z := (evalBlock copyBody m).update ctl 1
    have fz : SameOutside (stepCells A F) m z := keep.update (Finset.mem_union_left _ (by decide)) 1
    have src : readWordsAt z (ptr+2) (pairs qs) := by
      intro i hi
      rw [pairs_length] at hi
      apply (fz _ ?_).trans (more i (by rwa [pairs_length]))
      simp only [stepCells,copyRegs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; omega
    obtain ⟨v,rest,fr,first,second⟩ := ih (ptr+2) (A+1) (F+1) z (cursor_transfer cursor)
      (by omega) (by omega) (by omega) (by omega) src (fun x hx => words x (by simp [hx]))
    have guard := h.count
    have run := Steps.whileMore (r := (69:Reg)) (m := m) (by change 0 < m 69; rw [guard]; simp)
      (by change 256 < _; omega) (guard ▸ addr_word (w := w) _ (by omega)) step rest
    have grow : targetCells (A+1) (F+1) qs.length ⊆ targetCells A F (q::qs).length := by
      intro i hi; simp only [targetCells,cellRange,Finset.mem_union,Finset.mem_Ico,len] at hi ⊢
      rcases hi with e|e|e <;> first | exact Or.inl e | omega
    have sub : stepCells A F ⊆ targetCells A F (q::qs).length := by
      intro i hi; simp only [stepCells,copyRegs,targetCells,cellRange,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Ico,len] at hi ⊢; omega
    have zeroA : A ∉ targetCells (A+1) (F+1) qs.length := by
      simp only [targetCells,copyRegs,cellRange,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega
    have zeroF : F ∉ targetCells (A+1) (F+1) qs.length := by
      simp only [targetCells,copyRegs,cellRange,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega
    refine ⟨v,?_,(fz.mono sub).trans (fr.mono grow),?_,?_⟩
    · convert run using 1; rw [len]; omega
    · have ne : A ≠ 256 := by omega
      exact prepend ((fr A zeroA).trans (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply,ne] using wordA)) first
    · have ne : F ≠ 256 := by omega
      exact prepend ((fr F zeroF).trans (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply,ne] using wordF)) second

private def matrixInit : Ops := [.load 60 1,.add 61 60 64,.add 62 61 64,.add 69 62 64,.store 1 69,
  .add 69 64 5,.add 70 60 5,.add 71 61 5,.add 65 0 4]

def matrixBase (a : Input) (w : Window) := w.ptr+2*(a.n*a.n)+4
def matrixWords (a : Input) := (entries a.B).map (scaled (denominator a.B))

/-- Both copies are the cleared integer matrix, in row-major order. The
third slice is allocated, and is filled by the first Bird iteration. -/
structure MatrixBank (a : Input) (ell : ℚ) (w : Window) (m : Memory) : Prop extends ReadResult a ell m where
  A : m 60 = matrixBase a w
  F : m 61 = (matrixBase a w+a.n*a.n : ℕ)
  G : m 62 = (matrixBase a w+2*(a.n*a.n) : ℕ)
  brk : m 257 = (matrixBase a w+3*(a.n*a.n) : ℕ)
  matrix : readWordsAt m (matrixBase a w) (matrixWords a)
  working : readWordsAt m (matrixBase a w+a.n*a.n) (matrixWords a)
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi

private def initCells : Finset ℕ := {60,61,62,65,69,70,71,257}
private theorem init_matrix (w : Window) (N A : ℕ) (m : Memory) (capacity : A+3*N ≤ w.hi)
    (low : w.ptr+2 ≤ A) (base : m 0 = w.ptr) (brk : m 1 = 257) (start : m 257 = A)
    (one : m 3 = 1) (two : m 4 = 2) (zero : m 5 = 0) (cells : m 64 = N) (D : ℕ) (den : m 66 = D) :
    let u := evalBlock matrixInit m
    Steps w (block matrixInit) m u 9 ∧ SameOutside initCells m u ∧ Cursor D (w.ptr+2) A (A+N) N u ∧
      u 60 = A ∧ u 61 = (A+N : ℕ) ∧ u 62 = (A+2*N : ℕ) ∧ u 257 = (A+3*N : ℕ) := by
  have above := w.above
  have wp : addressBits w.ptr ≤ _ := addr_word (w := w) w.ptr (by omega)
  have wa : addressBits A ≤ _ := addr_word (w := w) A (by omega)
  have wn : addressBits N ≤ _ := addr_word (w := w) N (by omega)
  have w1 := addr_word (w := w) 1 (by omega); have w2 := addr_word (w := w) 2 (by omega)
  have w0 := addr_word (w := w) 0 (by omega); have wb := addr_word (w := w) 257 (by omega)
  have wF : bits ((A : ℤ)+N) ≤ _ := addr_word (w := w) (A+N) (by omega)
  have wG : bits ((A : ℤ)+N+N) ≤ _ := addr_word (w := w) (A+N+N) (by omega)
  have wH : bits ((A : ℤ)+N+N+N) ≤ _ := addr_word (w := w) (A+N+N+N) (by omega)
  refine ⟨Steps.block _ (by unfold matrixInit; copy_eval),evalBlock_frame (ops := matrixInit) (by
    unfold initCells matrixInit; copy_eval),?_,?_,?_,?_,?_⟩
  · constructor <;> unfold matrixInit <;> copy_eval
  all_goals unfold matrixInit; copy_eval

private theorem leftRead {m p xs ys} (h : readWordsAt m p (xs++ys)) : readWordsAt m p xs := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem_append_left hi)

theorem integer_matrix_path (a : Input) (ell : ℚ) (w : Window) (m : Memory) (prep : ReadResult a ell m)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (window : m 2 = w.hi) (raw : readWordsAt m (w.ptr+2) (pairs (entries a.B)))
    (start : m 257 = matrixBase a w) (capacity : matrixBase a w+3*(a.n*a.n) ≤ w.hi)
    (width : stdWidth a ≤ w.width) :
    ∃ u, Steps w integerMatrix m u (9+(14*(a.n*a.n)+3)) ∧ SameOutside (footprint w) m u ∧ MatrixBank a ell w u := by
  let N := a.n*a.n
  let A := matrixBase a w
  let v := evalBlock matrixInit m
  have above := w.above
  have low : w.ptr+2 ≤ A := by dsimp [A,matrixBase]; omega
  obtain ⟨head,keep,cur,aReg,fReg,gReg,bReg⟩ := init_matrix w N A m capacity low base brk start
    prep.one prep.two prep.zero prep.dimSq _ prep.product
  have rd := raw.keep keep (by omega) (by decide : initCells ⊆ Finset.range 258)
  have wds := integer_widths (a := a) width
  have len : (entries a.B).length = N := entries_length _
  have cur' : Cursor (denominator a.B) (w.ptr+2) A (A+N) (entries a.B).length v := len ▸ cur
  obtain ⟨u,loop,fr,stored,working⟩ := copy_loop (denominator a.B) (w.ptr+2) A (A+N) (entries a.B) v
    cur' (by omega) (by dsimp [A,matrixBase,N] at *; omega) (by omega) (by omega) rd wds.1 wds.2
  have reg (i : ℕ) (bound : i ≤ 257) (fresh : i ∉ copyRegs) : u i = v i := fr i (by
    rw [targetCells,Finset.mem_union]; rintro (bad|slot)
    · exact fresh bad
    · rcases Finset.mem_union.mp slot with side|side <;> have lo := (Finset.mem_Ico.mp side).1 <;> omega)
  have f (i : ℕ) (bound : i ≤ 257) (h : i ∉ initCells) (h' : i ∉ copyRegs) : u i = m i :=
    (reg i bound h').trans (keep i h)
  have owned : targetCells A (A+N) (entries a.B).length ⊆ footprint w := by
    intro i h; simp only [targetCells,copyRegs,cellRange,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico,footprint,Finset.mem_range] at h ⊢
    omega
  have bank : initCells ⊆ footprint w := (by decide : initCells ⊆ Finset.range 258).trans (Finset.subset_union_left ..)
  have path := head.seq (loop.seq (Steps.skip w u))
  refine ⟨u,by change Steps w ((block matrixInit).seq ((.whilePos 69 (block copyBody) : Text).seq .skip)) m u (9+(14*N+3)); simpa only [len,Nat.add_zero] using path,(keep.mono bank).trans (fr.mono owned),?_⟩
  exact ⟨⟨(f 3 (by decide) (by decide) (by decide)).trans prep.one,(f 4 (by decide) (by decide) (by decide)).trans prep.two,
    (f 5 (by decide) (by decide) (by decide)).trans prep.zero,(f 6 (by decide) (by decide) (by decide)).trans prep.dim,
    (f 7 (by decide) (by decide) (by decide)).trans prep.inputSize,(f 64 (by decide) (by decide) (by decide)).trans prep.dimSq,
    (f 66 (by decide) (by decide) (by decide)).trans prep.product,(f 67 (by decide) (by decide) (by decide)).trans prep.scaleNum,
    (f 68 (by decide) (by decide) (by decide)).trans prep.scaleDen⟩,(reg 60 (by decide) (by decide)).trans aReg,
    (reg 61 (by decide) (by decide)).trans fReg,(reg 62 (by decide) (by decide)).trans gReg,
    (reg 257 (by decide) (by decide)).trans bReg,stored,working,
    (f 0 (by decide) (by decide) (by decide)).trans base,(f 1 (by decide) (by decide) (by decide)).trans brk,
    (f 2 (by decide) (by decide) (by decide)).trans window⟩

/-- Original C3 packet through the two initialized integer copies, including
the break update and the storage used by a non-root caller's frame. -/
theorem matrix_prefix {a : Input} {ell : ℚ} {w : Window} (m : Memory)
    (pre : holds ((Request.prime (a := a) ell).input w) m) (words : (Request.prime (a := a) ell).widthOK) :
    ∃ u k, Steps w (.seq readPacket integerMatrix) m u k ∧ k ≤ 70*(a.S+a.n*a.n+1) ∧
      SameOutside (footprint w) m u ∧ MatrixBank a ell w u := by
  have original := original_input a ell w m pre
  obtain ⟨v,j,scan,bound,frame,data⟩ := read_path m pre words
  have rd := (leftRead original.body).keep frame (by have := w.above; omega) (by decide)
  obtain ⟨u,fill,keep,bank⟩ := integer_matrix_path a ell w v data ((frame _ (by decide)).trans original.packet.base)
    ((frame _ (by decide)).trans original.packet.brkReg) ((frame _ (by decide)).trans original.packet.top) rd ((frame _ (by decide)).trans original.scratch)
    original.capacity pre.choose_spec.1.2
  exact ⟨u,_,scan.seq fill,by omega,(frame.mono ((by decide : readCells ⊆ Finset.range 258).trans
    (Finset.subset_union_left ..))).trans keep,bank⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
