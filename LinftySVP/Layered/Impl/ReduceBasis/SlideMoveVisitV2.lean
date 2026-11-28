import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveBranchV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideMove

def moveTop {m d n hist} (hi : ℕ → ℕ) (l : Layout m d n hist) (dual : Bool) :=
  max (l.work+96) (max (chosenTop hi l dual)
    (max (LLL.limit l.work m d) (max (LLL.limit l.work d d) (SlideBlock.limit l.work m d n))))

noncomputable def movePrice {m d n hist} (o : Oracle) (l : Layout m d n hist) (B : Mat m d)
    (U : Change d) (i : ℕ) (dual : Bool) :=
  let A := C5.block (C5.applyChange B U) i n
  134+SlideBudget.actual (project l B U i dual)+(3+(3+(73+chosenFee o l A dual+63)+0))+
    SlideBudget.actual (finish o l B U i dual)

theorem move {m d n hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist)
    (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (vst : Visit s hi (SlideHistory.selected B U i n dual)) :
    Paid (moveAtText s.code) (region l (moveTop hi l dual)) (entry l B U i dual)
      (returned l (C5.moveAt o B U i n dual)) (movePrice o l B U i dual) := by
  let C := C5.applyChange B U
  let A := C5.block C i n
  let E := region l (moveTop hi l dual)
  have t₀ : l.work+96 ≤ moveTop hi l dual := le_max_left ..
  have t₁ : chosenTop hi l dual ≤ moveTop hi l dual := (le_max_left ..).trans (le_max_right ..)
  have t₂ : LLL.limit l.work m d ≤ moveTop hi l dual := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have t₃ : LLL.limit l.work d d ≤ moveTop hi l dual := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have t₄ : SlideBlock.limit l.work m d n ≤ moveTop hi l dual := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have start := SlideInstall.keepPaid (openFrame l B U i dual) (E := E)
    (by intro j hi; dsimp only [E,region]; move_open_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  let pre := project l B U i dual
  have prep : Paid (seqs beforeTexts) E (fun u => SlideMemory.Known (initial l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data) (SlideBudget.actual pre) := by
    apply SlideInstall.keepPaid ((SlideBudget.paid_iff pre _).mpr le_rfl)
      (by intro j hi; dsimp only [E,region]; move_num_bounds l) (fun _ h => h.1)
    intro u v h fr out; refine ⟨out,SlideDurable.keep fr ?_ h.2⟩
    intro j hj; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hj; move_num_bounds l
  have selected := SlideInstall.keepPaid (chooseV2 o s l B U i dual vst) (E := E)
    (by intro j hi; dsimp only [E,region]; (try simp only [areaBranch] at *); move_call_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  let post := finish o l B U i dual
  have last : Paid (seqs finishTexts) E (chosen o l B U i dual) (returned l (C5.moveAt o B U i n dual))
      (SlideBudget.actual post) := by
    apply SlideInstall.keepPaid ((SlideBudget.paid_iff post _).mpr le_rfl)
      (by intro j hi; dsimp only [E,region]; move_num_bounds l) (fun _ h => h.1)
    intro u v h fr out
    have calls : (C5.moveAt o B U i n dual).calls=(subRun o A dual).calls := by rw [model]
    refine ⟨out,?_⟩; rw [calls]; apply SlideDurable.keep fr _ h.2
    intro j hj
    change j∈SlideDurable.words l.desc l.data (hist++(subRun o A dual).calls) at hj
    have z := oneRecord o A dual
    have len : (hist++(subRun o A dual).calls).length=hist.length+1 := by simp [z.1]
    have amount : SlidePort.wordsUsed (hist++(subRun o A dual).calls)=SlidePort.wordsUsed hist+(n+2*(m*n)) := by rw [SlideDurable.used_append,z.2]
    simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,amount] at hj; move_num_bounds l
  have last₂ := SlideLink.paid (branches s.code) _ selected last
  have last₁ := SlideLink.paid beforeTexts _ prep last₂
  have full := SlideLink.paid (SlideCalls.enterNested::allocs.map SlideFrame.Action.text) _ start last₁
  exact full.widen (fun _ h => h) (fun _ h => h) (by
    change 134+(SlideBudget.actual pre+((3+(3+(73+chosenFee o l A dual+63)+0))+SlideBudget.actual post)) ≤
      134+SlideBudget.actual pre+(3+(3+(73+chosenFee o l A dual+63)+0))+SlideBudget.actual post
    omega)

theorem invokeMoveV2 {m d n hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (vst : Visit s hi (SlideHistory.selected B U i n dual))
    (fp ms ds bs us ss ls ts os old pk : ℕ) (x : Low) (hf : 257<fp) (sep : fp+96 ≤ l.fp)
    (logEnd : l.zp+n+2*(m*n) ≤ fp) (outRoom : Apart fp l.dst (2*(d*d)))
    (hm : ms<96) (hd : ds<96) (hb : bs<96) (hu : us<96) (hs : ss<96) (hl : ls<96) (ht : ts<96) (ho : os<96) :
    let r := C5.moveAt o B U i n dual
    Paid (SlideCalls.invoke (moveAtText s.code) (parentBindings ms ds bs us ss ls ts os)) (prepArea l.fp ∪ region l (moveTop hi l dual) ∪ resumeArea fp)
      (fun u => SlideMemory.Known (caller l fp ms ds bs us ss ls ts os i old pk dual x++[basis l.bp B,change l.up U]) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun v => SlideMemory.Known (afterCall l fp old pk x r) v ∧ SlideDurable.Packed v (hist++r.calls) l.desc l.data)
      (97+movePrice o l B U i dual+63) := by
  intro r
  let t := moveAtText s.code
  let bound := movePrice o l B U i dual
  let cap := moveTop hi l dual
  let xs := wires l ms ds bs us ss ls ts os i dual
  have child := move o s l B U i dual vst
  have record := SlideHistory.moveAt_calls o B U i n dual
  change r.calls=_ at record
  have count : r.calls.length=1 := by rw [record]; rfl
  have size : SlidePort.wordsUsed r.calls=n+2*(m*n) := by rw [record]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]
  let P (u : Memory) := (basis l.bp B).Holds u ∧ (change l.up U).Holds u ∧ SlideDurable.Packed u hist l.desc l.data
  let Q (u : Memory) := (change l.dst r.out).Holds u ∧ SlideDurable.Packed u (hist++r.calls) l.desc l.data
  have dh := outRoom.high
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
  have call : Paid t (region l cap) (fun u => SlideMemory.Known (passed f xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit f (report l r)) u ∧ Q u) bound := by
    apply child.widen _ _ le_rfl
    · intro u h
      have state : SlideMemory.Known (sub++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1,h.2.2.1,trivial⟩
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem state hit) ?_,h.2.2.2⟩
      slide_read_sources
    · intro u h; refine ⟨?_,?_,h.2⟩
      · apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit)
        slide_read_sources
      · exact known_of_mem h.1 (by simp [exitWords,r])
  have go := transaction t (parentBindings ms ds bs us ss ls ts os) xs false fp l.fp old pk x (report l r) (region l cap) bound P Q
    hf sep rfl (by
      intro a ha; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> assumption)
    (by change ([0,1,2,3,6,7,8,10,14,15,16] : List ℕ).Nodup; decide) guardP safe guardQ call
  apply go.widen _ _ le_rfl
  · intro u h; obtain ⟨state,b⟩ := (known_append _ _ _).mp h.1
    exact ⟨state,b.1,b.2.1,h.2⟩
  · intro u h; exact ⟨(known_append _ _ _).mpr ⟨h.1,h.2.1,trivial⟩,h.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
