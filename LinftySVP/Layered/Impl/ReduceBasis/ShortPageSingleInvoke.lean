import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideSingle
open SlidePrimal (Layout)

theorem singleCallP {m d hist} (w : Window) (l : Layout m d hist) (B : Mat m d) (r : Run (Change d)) (t : Text)
    (fp ms ds bs os old pk top fee : ℕ) (x : Low) (hf : 257<fp) (sep : fp+96 ≤ l.fp)
    (logEnd : l.zp+d+2*(m*d) ≤ fp) (outRoom : Apart fp l.dst (2*(d*d)))
    (hm : ms<96) (hd : ds<96) (hb : bs<96) (ho : os<96)
    (count : r.calls.length=1) (size : SlidePort.wordsUsed r.calls=d+2*(m*d))
    (space : l.fp+96<w.hi) (mw : m<w.hi) (dw : d<w.hi) (low : LowFits w x)
    (bill : (old+r.localOps).size ≤ (w.env 0).width) (peak : (max pk r.peak).size ≤ (w.env 0).width)
    (child : Top.PFrag w t (region l top) (SlidePrimal.entry l B) (returned l r) fee) :
    Top.PFrag w (SlideCalls.invoke t (bindings ms ds bs os)) (prepArea l.fp ∪ region l top ∪ resumeArea fp)
      (fun u => SlideMemory.Known (caller l fp ms ds bs os old pk x++[basis l.bp B]) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun v => SlideMemory.Known (afterCall l fp old pk x r) v ∧ SlideDurable.Packed v (hist++r.calls) l.desc l.data)
      (73+fee+63) := by
  let xs := args l ms ds bs os
  let P (u : Memory) := (basis l.bp B).Holds u ∧ SlideDurable.Packed u hist l.desc l.data
  let Q (u : Memory) := (change l.dst r.out).Holds u ∧ SlideDurable.Packed u (hist++r.calls) l.desc l.data
  have df := outRoom.separated
  change l.dst+2*(d*d) ≤ fp ∨ fp+96 ≤ l.dst at df
  have dlen : (hist++r.calls).length=hist.length+1 := by simp [count]
  have dwords : SlidePort.wordsUsed (hist++r.calls)=SlidePort.wordsUsed hist+(d+2*(m*d)) := by rw [SlideDurable.used_append,size]
  have guardP {u v : Memory} (fr : SameOutside (prepArea l.fp) u v) (h : P u) : P v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change l.bp+i.val∉_; have := i.isLt
      change i.val<2*(m*d) at this
      primal_bounds l
    · intro i hi; primal_bounds l
  have safe : Safe (region l top) (savedCaller fp l.fp old pk x) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr
    all_goals simp only [region,Finset.mem_union,Finset.mem_Ico]; primal_layout l
  have guardQ {u v : Memory} (fr : SameOutside (resumeArea fp) u v) (h : Q u) : Q v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change l.dst+i.val∉_; have := i.isLt; change i.val<2*(d*d) at this; primal_bounds l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,dlen,dwords] at hi; primal_bounds l
  let f := l.fp
  let sub := [reg 3 f,field f 11 l.cp,field f 0 m,field f 1 d,field f 2 l.bp,field f 10 l.dst,
    field f 14 l.rp,field f 15 l.zp,field f 16 hist.length]
  have call : Top.PFrag w t (region l top) (fun u => SlideMemory.Known (passed f xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit f (report l r)) u ∧ Q u) fee := by
    apply widenWindow child _ _ le_rfl
    · intro u h
      have state : SlideMemory.Known (sub++[basis l.bp B]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1,trivial⟩
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem state hit) ?_,h.2.2⟩
      slide_read_sources
    · intro u h; refine ⟨?_,?_,h.2⟩
      · apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit)
        slide_read_sources
      · exact known_of_mem h.1 (by simp)
  have rwds : ReportFits w old pk (report l r) := by
    refine ⟨bill,peak,?_,?_,?_,Nat.zero_le _⟩
    · apply Top.abBelow (x := l.rp+5); primal_layout l
    · apply Top.abBelow (x := l.zp+d+2*(m*d)); primal_layout l
    · apply Top.abBelow (x := hist.length+1); primal_layout l
  have go := tourTransactionP w t (bindings ms ds bs os) xs false fp l.fp old pk x (report l r) (region l top) fee P Q
    hf sep space rfl (by
      intro a ha; simp only [xs,args,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> assumption)
    (by change ([0,1,2,10,14,15,16] : List ℕ).Nodup; decide) (by
      intro a ha; simp only [xs,args,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> primal_layout l)
    low rwds guardP safe guardQ call
  apply widenWindow go _ _ le_rfl
  · intro u h; obtain ⟨state,b⟩ := (known_append _ _ _).mp h.1
    exact ⟨state,b.1,h.2⟩
  · intro u h; exact ⟨(known_append _ _ _).mpr ⟨h.1,h.2.1,trivial⟩,h.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
