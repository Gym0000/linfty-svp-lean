import LinftySVP.Layered.Impl.ReduceBasis.MVSortPair

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

theorem at_add (p i j : ℕ) : atRecord (atRecord p i) j=atRecord p (i+j) := by dsimp [atRecord]; ring

/-- Process the remaining, consecutive runs. The bound on the last run may be strict. -/
theorem pairs_path {p q n'} (lay : Layout p q n') (rs : List (List Key)) (w pos : ℕ) (v : Memory)
    (shape : Proper w rs) (size : pos+rs.flatten.length=n') (srcBuf : Buffer v (atRecord p pos) rs.flatten)
    (h : PairAt v p q n' w pos) (leftN : v merging.val=((n'-pos : ℕ) : ℤ)) :
    ∃ u, Physical (.whilePos merging pair) v u ∧ SameOutside (pairRegs∪Finset.Ico (atRecord q pos) (atRecord q n')) v u ∧
      Buffer u (atRecord q pos) (mergeRuns rs).flatten := by
  let D := pairRegs∪Finset.Ico (atRecord q pos) (atRecord q n')
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide)
  match rs with
  | [] =>
    have eq : pos=n' := by simpa using size
    exact ⟨_,Physical.stop (by simp [leftN,eq]),(SameOutside.refl D v).update ctlD 1,fun z => Fin.elim0 z⟩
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
        simp [rest,b,finishAt] at length ⊢
        omega
      | cons c cs =>
        have ac := shape.1.2.2 (by simp)
        have cw := shape.2.1.2.1
        change c.length≤w at cw
        cases cs with
        | nil => simp [finishAt,b,rest] at length ⊢; omega
        | cons e es =>
          have bc := shape.2.1.2.2 (by simp)
          simp [finishAt,b,rest] at length ⊢; omega
    have ss := srcBuf
    rw [spec.1,List.append_assoc] at ss
    obtain ⟨A,B⟩ := ss.split
    obtain ⟨B,C⟩ := B.split
    rw [at_add] at B
    rw [at_add,at_add] at C
    rw [← Nat.add_assoc] at C
    obtain ⟨u,one,vu,buf,nxt,remN⟩ := pair_path lay a b w pos v h A B limits.1 limits.2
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
    obtain ⟨z,tail,ez,out⟩ := pairs_path lay rest w finishAt e shapeRest length srcTail state ((reset _ (by decide)).trans remN)
    have atEnd : atRecord (atRecord q pos) (meld a b).length=atRecord q finishAt := by rw [at_add,merge_length]; dsimp [finishAt]; congr 1; omega
    have eqLen : atRecord q pos+3*(meld a b).length=atRecord q finishAt := atEnd
    have old := buf.keep ((reset.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide : ctl∈pairRegs)))).trans ez) (by
      intro i hit; obtain ⟨l,t⟩ := Finset.mem_Ico.mp hit
      rw [eqLen] at t; dsimp [atRecord] at l
      exact Finset.notMem_union.mpr ⟨fun x => by have j := (Finset.mem_Ico.mp ((show pairRegs⊆Finset.Ico 10 257 by decide) x)).2; omega,
        fun x => by have j := (Finset.mem_Ico.mp x).1; omega⟩)
    have pref : firstD⊆D := Finset.union_subset_union (by rfl)
      (Finset.Ico_subset_Ico le_rfl (by dsimp [atRecord]; omega))
    have suff : pairRegs∪Finset.Ico (atRecord q finishAt) (atRecord q n')⊆D := Finset.union_subset_union (by rfl)
      (Finset.Ico_subset_Ico (by dsimp [atRecord,finishAt]; omega) le_rfl)
    refine ⟨_,Physical.more (by rw [leftN]; exact_mod_cast Nat.sub_pos_of_lt posFit) one tail,(first.mono pref).trans (ez.mono suff),?_⟩
    rw [spec.2]; exact old.append (atEnd ▸ out)
termination_by rs.length
decreasing_by cases more <;> simp [rest] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
