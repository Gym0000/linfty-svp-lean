import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
open private clamp_path from LinftySVP.Layered.Impl.ReduceBasis.MVSortPair
set_option maxRecDepth 10000

theorem pair_count {p q n'} (lay : Layout p q n') (L R' : List Key) (w pos : ℕ) (v : Memory) (h : PairAt v p q n' w pos)
    (leftBuf : Buffer v (atRecord p pos) L) (rightBuf : Buffer v (atRecord p (pos+L.length)) R')
    (split : min (pos+w) n'=pos+L.length) (stop : min (pos+L.length+w) n'=pos+L.length+R'.length) :
    Executed.count pair v ≤ 19+41*(L.length+R'.length) := by
  let endAt := pos+L.length+R'.length
  let mid := pos+L.length
  obtain ⟨a,leftInit,va,middleVal⟩ := clamp_path middle first v pos w n' h.first h.span h.n h.lit.1 (by decide) (by decide)
  have middleA : a middle.val=(mid : ℤ) := by simpa only [mid,split] using middleVal
  obtain ⟨b,rightInit,ab,lastVal⟩ := clamp_path finish middle a mid w n' middleA ((va _ (by decide)).trans h.span)
    ((va _ (by decide)).trans h.n) ((va 44 (by decide)).trans h.lit.1) (by decide) (by decide)
  let os : Ops := [mov left first,mov right middle,mov cursor first,.sub countLeft finish first]
  let c := evalBlock os b
  have init := Physical.blockRun os b (by simp [os,mov,Named.Op.lower])
  have bc := evalBlock_frame (ops := os) (m := b) (d := ({215,218,219,220} : Finset ℕ)) (by
    simp [os,left,right,cursor,countLeft,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let A : Finset ℕ := {47,213,214,ctl}
  have vb : SameOutside A v b := (va.mono (by decide)).trans (ab.mono (by decide))
  let B := A ∪ ({215,218,219,220} : Finset ℕ)
  have vc : SameOutside B v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
  have f : b 212=(pos : ℤ) := (vb _ (by decide)).trans h.first
  have m : b 213=(mid : ℤ) := (ab _ (by decide)).trans middleA
  have e : b 214=(endAt : ℤ) := by
    change b 214=↑(min (mid+w) n') at lastVal; simpa only [mid,endAt,stop] using lastVal
  have zz := (vb 44 (by decide)).trans h.lit.1
  have values : c left.val=(pos : ℤ) ∧ c right.val=(mid : ℤ) ∧ c cursor.val=(pos : ℤ) ∧ c countLeft.val=((L.length+R'.length : ℕ) : ℤ) := by
    simp [c,os,mov,MV.zero,left,right,cursor,countLeft,first,middle,finish,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,zz,f,m,e,endAt]; ring
  have state : MergeAt c p q pos mid (pos+L.length) (mid+R'.length) pos (L.length+R'.length) :=
    ⟨(vc _ (by decide)).trans h.src,(vc _ (by decide)).trans h.dst,values.1,values.2.1,(bc _ (by decide)).trans m,
      (bc _ (by decide)).trans e,values.2.2.1,values.2.2.2,local_literals (vc.mono (by decide : B⊆locals 221)) h.lit⟩
  have keepBuf {i xs} (q : Buffer v (atRecord p i) xs) : Buffer c (atRecord p i) xs := q.keep vc (by
    intro a hit w; have lo := (Finset.mem_Ico.mp hit).1
    have u := (show B⊆Finset.Ico 10 257 by decide) w; simp at u; dsimp [atRecord] at lo; have := lay.sourceHigh; omega)
  have cap : endAt≤n' := by dsimp [endAt]; rw [← stop]; exact Nat.min_le_right _ _
  obtain ⟨u,merge,_,_⟩ := merge_path lay L R' pos mid pos c (keepBuf leftBuf) (keepBuf rightBuf)
    (by omega) cap (by dsimp [endAt] at cap; omega) state
  let tail : Ops := [mov first finish,.sub merging n first]
  have last := Physical.blockRun tail u (by simp [tail,mov,Named.Op.lower])
  let tailParts : List Text := [block os,.whilePos countLeft mergeOne,block tail]
  have prep := Physical.append leftInit rightInit
  have after := last.seq (Physical.skip _)
  have rest := merge.seq after
  have mergeCost := merge_count lay L R' pos mid pos c (keepBuf leftBuf) (keepBuf rightBuf)
    (by omega) cap (by dsimp [endAt] at cap; omega) state
  have preCost := Executed.straight_bound prep (k := 10) (by rfl)
  change Executed.count (seqs ((clampParts middle first++clampParts finish middle)++tailParts)) v ≤ _
  rw [Executed.append_count (ys := tailParts) prep (init.seq rest)]
  change _+Executed.count (.seq (block os) (.seq (.whilePos countLeft mergeOne) (.seq (block tail) .skip))) b ≤ _
  rw [Executed.seq init rest,Executed.seq merge after,Executed.seq last (Physical.skip _),Executed.skip,
    Executed.block os b (by simp [os,mov,Named.Op.lower]),Executed.block tail u (by simp [tail,mov,Named.Op.lower])]
  change _+(4+(_+(2+0))) ≤ _
  omega

theorem pairs_count {p q n'} (lay : Layout p q n') (rs : List (List Key)) (w pos : ℕ) (v : Memory)
    (shape : Proper w rs) (size : pos+rs.flatten.length=n') (srcBuf : Buffer v (atRecord p pos) rs.flatten)
    (h : PairAt v p q n' w pos) (leftN : v merging.val=((n'-pos : ℕ) : ℤ)) :
    Executed.count (.whilePos merging pair) v ≤ 3+63*(n'-pos) := by
  match rs with
  | [] =>
    have eq : pos=n' := by simpa using size
    rw [Executed.stop (by simp [leftN,eq])]
    omega
  | a::more =>
    let b := more.headD []
    let rest := more.tail
    let finishAt := pos+a.length+b.length
    have spec : (a::more).flatten=a++b++rest.flatten ∧ (mergeRuns (a::more)).flatten=meld a b++(mergeRuns rest).flatten := by
      cases more with
      | nil => simp [b,rest,mergeRuns,meld]
      | cons c cs => simp [b,rest,mergeRuns,List.append_assoc]
    have shapeRest : Proper w rest := by cases more with
      | nil => trivial
      | cons c cs => exact shape.2.2
    have length : finishAt+rest.flatten.length=n' := by
      rw [spec.1] at size; simp only [List.length_append] at size; dsimp [finishAt]; omega
    have posFit : pos<n' := by have := shape.1.1; dsimp [finishAt] at length; omega
    have limits : min (pos+w) n'=pos+a.length ∧ min (pos+a.length+w) n'=finishAt := by
      have aw := shape.1.2.1
      cases more with
      | nil =>
        have rr : finishAt=pos+a.length := by simp [finishAt,b]
        have endN : finishAt=n' := by simpa [rest] using length
        omega
      | cons c cs =>
        have ac := shape.1.2.2 (by simp)
        have cw : c.length≤w := shape.2.1.2.1
        have eb : b.length=c.length := rfl
        have l₁ : pos+w=pos+a.length := by rw [ac]
        have l₂ : pos+a.length≤n' := by dsimp [finishAt] at length; omega
        refine ⟨by rw [l₁,min_eq_left l₂],?_⟩
        cases cs with
        | nil =>
          have endN : finishAt=n' := by simpa [rest] using length
          have room : n'≤pos+a.length+w := by dsimp [finishAt] at endN; omega
          rw [min_eq_right room,endN]
        | cons e es =>
          have bc : c.length=w := shape.2.1.2.2 (by simp)
          have matchEnd : pos+a.length+w=finishAt := by dsimp [finishAt]; rw [eb,bc]
          rw [matchEnd,min_eq_left (by omega)]
    have ss := srcBuf
    rw [spec.1,List.append_assoc] at ss
    obtain ⟨A,B⟩ := ss.split
    obtain ⟨B,C⟩ := B.split
    rw [at_add] at B
    rw [at_add,at_add] at C
    rw [← Nat.add_assoc] at C
    obtain ⟨u,one,vu,_,nxt,remN⟩ := pair_path lay a b w pos v h A B limits.1 limits.2
    let e := u.update ctl 1
    let firstD := pairRegs∪Finset.Ico (atRecord q pos) (atRecord q finishAt)
    have reset : SameOutside {ctl} u e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have first : SameOutside firstD v e := vu.update (Finset.mem_union_left _ (by decide)) 1
    have high := lay.destHigh
    have srcTail : Buffer e (atRecord p finishAt) rest.flatten := by
      apply lay.keep_buffer C (by omega) (show pos+(a.length+b.length)≤n' by dsimp [finishAt] at length; omega) _ (by decide : pairRegs⊆Finset.Ico 10 257)
      have eq : atRecord q finishAt=atRecord q pos+3*(a.length+b.length) := by dsimp [atRecord,finishAt]; ring
      simpa only [firstD,eq] using first
    have reg (i : MV.R) (no : i.val∉pairRegs) := first i.val (by have := i.isLt; simp [firstD,atRecord,no]; omega)
    have state : PairAt e p q n' w finishAt := ⟨(reg src (by decide)).trans h.src,(reg dst (by decide)).trans h.dst,
      (reg n (by decide)).trans h.n,(reg span (by decide)).trans h.span,(reset _ (by decide)).trans nxt,
      (reg 44 (by decide)).trans h.lit.1,(reg 45 (by decide)).trans h.lit.2.1,(reg 46 (by decide)).trans h.lit.2.2⟩
    have next := (reset _ (by decide : merging.val∉({ctl} : Finset ℕ))).trans remN
    obtain ⟨_,tail,_⟩ := pairs_path lay rest w finishAt e shapeRest length srcTail state next
    have later := pairs_count lay rest w finishAt e shapeRest length srcTail state next
    have cost := pair_count lay a b w pos v h A B limits.1 limits.2
    have active : 0<v merging.val := by rw [leftN]; exact_mod_cast Nat.sub_pos_of_lt posFit
    rw [Executed.whileMore active one tail]
    change 3+Executed.count pair v+Executed.count (.whilePos merging pair) e ≤ _
    have adv := shape.1.1
    dsimp only [finishAt] at length later
    omega
termination_by rs.length
decreasing_by cases more <;> simp

theorem pass_count {p q n' w v} (lay : Layout p q n') (rs : List (List Key)) (h : PassAt v p q n' w)
    (proper : Proper w rs) (size : rs.flatten.length=n') (data : Buffer v p rs.flatten) :
    Executed.count pass v ≤ 10+63*n' := by
  let init : Ops := [.const first 0,mov merging n]
  let a := evalBlock init v
  have step := Physical.blockRun init v (by simp [init,mov,Named.Op.lower])
  have va := evalBlock_frame (ops := init) (m := v) (d := ({212,224} : Finset ℕ)) (by
    simp [init,first,merging,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have zn : v 44=0 := h.lit.1
  have cap : v 206=(n' : ℤ) := h.n
  have start : a first.val=0 ∧ a merging.val=(n' : ℤ) := by
    simp [a,init,mov,first,merging,n,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zn,cap]
  have head : PairAt a p q n' w 0 := ⟨(va _ (by decide)).trans h.src,(va _ (by decide)).trans h.dst,
    (va _ (by decide)).trans h.n,(va _ (by decide)).trans h.span,start.1,
    local_literals (va.mono (by decide : ({212,224} : Finset ℕ)⊆locals 225)) h.lit⟩
  have input : Buffer a (atRecord p 0) rs.flatten := by
    simpa [atRecord] using data.keep va (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; simp; omega)
  obtain ⟨b,go,_,_⟩ := pairs_path lay rs w 0 a proper (by simpa using size) input head (by simpa using start.2)
  have mid := pairs_count lay rs w 0 a proper (by simpa using size) input head (by simpa using start.2)
  let os : Ops := [mov 226 src,mov src dst,mov dst 226,.add span span span,.sub passing n span]
  have last := Physical.blockRun os b (by simp [os,mov,Named.Op.lower])
  have after := last.seq (Physical.skip _)
  change Executed.count (.seq (block init) (.seq (.whilePos merging pair) (.seq (block os) .skip))) v ≤ _
  rw [Executed.seq step (go.seq after),Executed.seq go after,Executed.seq last (Physical.skip _),Executed.skip,
    Executed.block init v (by simp [init,mov,Named.Op.lower]),Executed.block os b (by simp [os,mov,Named.Op.lower])]
  change 2+(_+(5+0)) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
