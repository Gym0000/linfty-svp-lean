import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortPair

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel MV MV.Sort
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem pairsRun {win : Window} {p q n' T X W} (limits : Room p q n' T X W) (rs : List (List Key)) (w pos : ℕ) (v : Memory)
    (shape : Proper w rs) (size : pos+rs.flatten.length=n') (srcBuf : Buffer v (atRecord p pos) rs.flatten)
    (h : PairAt v p q n' w pos) (leftN : v merging.val=((n'-pos : ℕ) : ℤ)) (wn : w ≤ n')
    (keys : KeysOK W X rs.flatten) (top : T≤win.hi) (wide : X≤(win.env 0).width) :
    ∃ u k, Steps win (.whilePos merging pair) v u k := by
  let lay := limits.layout
  have srcEnd := limits.source
  have hi := lay.sourceHigh
  have room : 257≤win.hi := by omega
  have guardW : bits (v merging.val)≤(win.env 0).width := leftN ▸ word limits.address wide _ (by omega)
  match rs with
  | [] =>
    exact ⟨_,_,Steps.whileDone (by simp [leftN,(by simpa using size)]) room guardW⟩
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
    have ends : min (pos+w) n'=pos+a.length ∧ min (pos+a.length+w) n'=finishAt := by
      have aw := shape.1.2.1
      cases more with
      | nil =>
        have rr : finishAt=pos+a.length := by simp [finishAt,b]
        have endN : finishAt=n' := by simpa [rest] using length
        omega
      | cons c cs =>
        have cw : c.length≤w := shape.2.1.2.1
        have eb : b.length=c.length := rfl
        have l₁ : pos+w=pos+a.length := by rw [(shape.1.2.2 (by simp))]
        refine ⟨by rw [l₁,min_eq_left (by (dsimp [finishAt] at length; omega))],?_⟩
        cases cs with
        | nil =>
          have endN : finishAt=n' := by simpa [rest] using length
          rw [min_eq_right (by (dsimp [finishAt] at endN; omega)),endN]
        | cons e es =>
          have matchEnd : pos+a.length+w=finishAt := by dsimp [finishAt]; rw [eb,(shape.2.1.2.2 (by simp))]
          rw [matchEnd,min_eq_left (by omega)]
    have ss := srcBuf
    rw [spec.1,List.append_assoc] at ss
    obtain ⟨A,B⟩ := ss.split
    obtain ⟨B,C⟩ := B.split
    rw [at_add] at B
    rw [at_add,at_add] at C
    rw [← Nat.add_assoc] at C
    obtain ⟨u,one,vu,_,nxt,remN⟩ := pair_path lay a b w pos v h A B ends.1 ends.2
    have goodA : KeysOK W X a := fun k hk => keys k (by rw [spec.1]; simp [hk])
    have goodB : KeysOK W X b := fun k hk => keys k (by rw [spec.1]; simp [hk])
    have goodR : KeysOK W X rest.flatten := fun k hk => keys k (by rw [spec.1]; simp [hk])
    obtain ⟨u0,k,step⟩ := pairRun limits a b w pos v h A B ends.1 ends.2 wn goodA goodB top wide
    have eq : u0=u := one.memory step
    subst u0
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
    obtain ⟨z,j,tail⟩ := pairsRun limits rest w finishAt e shapeRest length srcTail state next wn goodR top wide
    exact ⟨_,_,Steps.whileMore (by (rw [leftN]; exact_mod_cast Nat.sub_pos_of_lt posFit)) room guardW step tail⟩
termination_by rs.length
decreasing_by cases more <;> simp

theorem passRun {win : Window} {p q n' w v T X W} (limits : Room p q n' T X W) (rs : List (List Key)) (h : PassAt v p q n' w)
    (proper : Proper w rs) (size : rs.flatten.length=n') (data : Buffer v p rs.flatten) (wn : w ≤ n')
    (keys : KeysOK W X rs.flatten) (top : T≤win.hi) (wide : X≤(win.env 0).width) :
    ∃ u k, Steps win pass v u k := by
  let lay := limits.layout
  have srcEnd := limits.source
  have dstEnd := limits.dest
  have hi := lay.sourceHigh
  let init : Ops := [.const first 0,mov merging n]
  let a := evalBlock init v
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
  have initial : safeBlock win init v := by
    simp [init,first,merging,n,mov,MV.zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,zn,cap,show bits (0:ℤ)≤_ from word limits.address wide 0 (Nat.zero_le _),show addressBits n'≤_ from word limits.address wide _ (by omega)] <;> omega
  obtain ⟨b0,j,loop⟩ := pairsRun limits rs w 0 a proper (by simpa using size) input head (by simpa using start.2) wn keys top wide
  obtain ⟨b,go,ab,sorted⟩ := pairs_path lay rs w 0 a proper (by simpa using size) input head (by simpa using start.2)
  have eq : b0=b := go.memory loop
  subst b0
  have fr : SameOutside (pairRegs∪Finset.Ico q (q+3*n')) a b := by simpa [atRecord] using ab
  have keep (i : R) (no : i.val∉pairRegs) := fr i.val (by have := i.isLt; have := lay.destHigh; simp [no]; omega)
  have pB : b 204=(p : ℤ) := (keep src (by decide)).trans head.src
  have qB : b 205=(q : ℤ) := (keep dst (by decide)).trans head.dst
  have nB : b 206=(n' : ℤ) := (keep n (by decide)).trans head.n
  have wB : b 211=(w : ℤ) := (keep span (by decide)).trans head.span
  have zB : b 44=0 := (keep 44 (by decide)).trans head.lit.1
  let finish : Ops := [mov 226 src,mov src dst,mov dst 226,.add span span span,.sub passing n span]
  have twice : bits ((w:ℤ)+w)≤(win.env 0).width := by
    simpa only [Nat.cast_add] using word limits.address wide (w+w) (by omega)
  have safe : safeBlock win finish b := by
    simp [finish,src,dst,span,passing,n,mov,MV.zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,pB,qB,nB,wB,zB,twice,show bits (0:ℤ)≤_ from word limits.address wide 0 (Nat.zero_le _),
      show addressBits p≤_ from word limits.address wide _ (by omega),show addressBits q≤_ from word limits.address wide _ (by omega),
      show addressBits n'≤_ from word limits.address wide _ (by omega),show addressBits w≤_ from word limits.address wide _ (by omega)] <;> omega
  exact ⟨_,_,(Steps.block init initial).seq (loop.seq ((Steps.block finish safe).seq (Steps.skip _ _)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
