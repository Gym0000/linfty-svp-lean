import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideVisitV2 SlideMove

theorem invokeMoveP {m d n hist} (w : Window) (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (child : Top.PFrag w (moveAtText s.code) (region l (moveTop hi l dual)) (entry l B U i dual)
      (SlideMove.returned l (C5.moveAt o B U i n dual)) (movePrice o l B U i dual))
    (fp ms ds bs us ss ls ts os old pk : ℕ) (x : Low) (hf : 257<fp) (sep : fp+96 ≤ l.fp)
    (logEnd : l.zp+n+2*(m*n) ≤ fp) (outRoom : Apart fp l.dst (2*(d*d)))
    (hm : ms<96) (hd : ds<96) (hb : bs<96) (hu : us<96) (hs : ss<96) (hl : ls<96) (ht : ts<96) (ho : os<96)
    (space : l.fp+96<w.hi) (mw : m<w.hi) (dw : d<w.hi) (nw : n<w.hi) (iw : i<w.hi)
    (low : LowFits w x) (bill : (old+(C5.moveAt o B U i n dual).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (C5.moveAt o B U i n dual).peak).size ≤ (w.env 0).width) :
    let r := C5.moveAt o B U i n dual
    Top.PFrag w (SlideCalls.invoke (moveAtText s.code) (parentBindings ms ds bs us ss ls ts os)) (prepArea l.fp ∪ region l (moveTop hi l dual) ∪ resumeArea fp)
      (fun u => SlideMemory.Known (caller l fp ms ds bs us ss ls ts os i old pk dual x++[basis l.bp B,change l.up U]) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun v => SlideMemory.Known (afterCall l fp old pk x r) v ∧ SlideDurable.Packed v (hist++r.calls) l.desc l.data)
      (97+movePrice o l B U i dual+63) := by
  intro r
  let t := moveAtText s.code
  let bound := movePrice o l B U i dual
  let cap := moveTop hi l dual
  let xs := wires l ms ds bs us ss ls ts os i dual
  have record := SlideHistory.moveAt_calls o B U i n dual
  change r.calls=_ at record
  have count : r.calls.length=1 := by rw [record]; rfl
  have size : SlidePort.wordsUsed r.calls=n+2*(m*n) := by rw [record]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]
  let P (u : Memory) := (basis l.bp B).Holds u ∧ (change l.up U).Holds u ∧ SlideDurable.Packed u hist l.desc l.data
  let Q (u : Memory) := (change l.dst r.out).Holds u ∧ SlideDurable.Packed u (hist++r.calls) l.desc l.data
  have df := outRoom.separated
  change l.dst+2*(d*d) ≤ fp ∨ fp+96 ≤ l.dst at df
  have dlen : (hist++r.calls).length=hist.length+1 := by simp [count]
  have dwords : SlidePort.wordsUsed (hist++r.calls)=SlidePort.wordsUsed hist+(n+2*(m*n)) := by rw [SlideDurable.used_append,size]
  have guardP {u v : Memory} (fr : SameOutside (prepArea l.fp) u v) (h : P u) : P v := by
    refine ⟨fun j => (fr _ ?_).trans (h.1 j),fun j => (fr _ ?_).trans (h.2.1 j),SlideDurable.keep fr ?_ h.2.2⟩
    · change l.bp+j.val∉_; have := j.isLt; change j.val<2*(m*d) at this; move_invoke_bounds l
    · change l.up+j.val∉_; have := j.isLt; change j.val<2*(d*d) at this; move_invoke_bounds l
    · intro i hi; move_invoke_bounds l
  have safe : Safe (region l cap) (savedCaller fp l.fp old pk x) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr
    all_goals simp only [region,Finset.mem_union,Finset.mem_Ico]; move_layout l
  have guardQ {u v : Memory} (fr : SameOutside (resumeArea fp) u v) (h : Q u) : Q v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change l.dst+i.val∉_; have := i.isLt; change i.val<2*(d*d) at this; move_invoke_bounds l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,dlen,dwords] at hi; move_invoke_bounds l
  let f := l.fp
  let sub := [reg 3 f,field f 11 l.cp,field f 0 m,field f 1 d,field f 2 l.bp,field f 3 l.up,field f 6 i,field f 7 n,field f 8 dual.toNat,field f 10 l.dst,
    field f 14 l.rp,field f 15 l.zp,field f 16 hist.length]
  have call : Top.PFrag w t (region l cap) (fun u => SlideMemory.Known (passed f xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit f (report l r)) u ∧ Q u) bound := by
    apply widenWindow child _ _ le_rfl
    · intro u h
      have state : SlideMemory.Known (sub++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1,h.2.2.1,trivial⟩
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem state hit) ?_,h.2.2.2⟩
      slide_read_sources
    · intro u h; refine ⟨?_,?_,h.2⟩
      · apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit)
        slide_read_sources
      · exact known_of_mem h.1 (by simp [exitWords,r])
  have tag : dual.toNat<w.hi := by cases dual <;> dsimp <;> omega
  have rwds : ReportFits w old pk (report l r) := by
    refine ⟨bill,peak,?_,?_,?_,Nat.zero_le _⟩
    · apply Top.abBelow (x := l.rp+5); move_layout l
    · apply Top.abBelow (x := l.zp+n+2*(m*n)); move_layout l
    · apply Top.abBelow (x := hist.length+1); move_layout l
  have go := tourTransactionP w t (parentBindings ms ds bs us ss ls ts os) xs false fp l.fp old pk x (report l r) (region l cap) bound P Q
    hf sep space rfl (by
      intro a ha; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> assumption)
    (by change ([0,1,2,3,6,7,8,10,14,15,16] : List ℕ).Nodup; decide) (by
      intro a ha; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> move_layout l)
    low rwds guardP safe guardQ call
  apply widenWindow go _ _ le_rfl
  · intro u h; obtain ⟨state,b⟩ := (known_append _ _ _).mp h.1
    exact ⟨state,b.1,b.2.1,h.2⟩
  · intro u h; exact ⟨(known_append _ _ _).mpr ⟨h.1,h.2.1,trivial⟩,h.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
