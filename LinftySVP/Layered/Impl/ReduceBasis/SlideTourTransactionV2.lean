import LinftySVP.Layered.Impl.ReduceBasis.SlideOneTourRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualVisitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)
open SlideInner (loopFp loopWork)
open private either from LinftySVP.Layered.Impl.ReduceBasis.SlideOneTourRun

theorem invokeText {m d k total} (o : Oracle) (t : Text) (l : Layout m d k total) (B : Mat m d)
    (fuel n : ℕ) (U : Change d) (s : Ledger) (tag : Bool) (top cost : ℕ) (space : moveFp l+96 ≤ top)
    (hit : SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total)
    (child : let r := C5.tour o B k U
      Paid t (SlideTourFrame.area l top) (SlideShort.WithHistory l (SlideTourFrame.inputs l B U s.calls) s.calls)
        (SlideShort.WithHistory l (SlideTourFrame.output l s.calls r) (s.calls++r.calls)) cost) :
    let r := C5.tour o B k U
    Paid (SlideCalls.invoke t bindings true) (SlideInner.loopArea l top)
      (SlideShort.WithHistory l (staged l B fuel n U s tag) s.calls)
      (SlideShort.WithHistory l (returned l B fuel n s r) (s.calls++r.calls)) (85+cost+65) := by
  intro r
  let fp := loopFp l
  let cp := loopWork l
  let qs := s.calls++r.calls
  let xs := wires l s.calls
  let x := low n tag
  let y : Report := ⟨r.localOps,r.peak,l.desc+5*qs.length,l.data+SlidePort.wordsUsed qs,qs.length,r.out.1.toNat⟩
  let D := SlideTourFrame.area l top
  let P (u : Memory) := SlideMemory.Known [basis l.bp B,change l.up U] u ∧ SlideDurable.Packed u s.calls l.desc l.data
  let Q (u : Memory) := (change l.up r.out.2).Holds u ∧ SlideDurable.Packed u qs l.desc l.data
  have old := hit.left
  have n0 := old.count; have z0 := old.data
  have n1 : qs.length ≤ total.length := hit.count
  have z1 : SlidePort.wordsUsed qs ≤ SlidePort.wordsUsed total := hit.data
  have keepP {u v : Memory} (fr : SameOutside (prepArea cp) u v) (h : P u) : P v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; constructor <;> apply park_plane <;> intro _ _ _
      all_goals dsimp only [cp] at *; one_tour_bounds l
    · intro j hi; dsimp only [cp] at *; one_tour_bounds l
  have safe : Safe D (savedCaller fp cp s.ops s.peak x) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; dsimp only [D,cp,fp] at *; one_tour_bounds l
  have keepQ {u v : Memory} (fr : SameOutside (resumeArea fp) u v) (h : Q u) : Q v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change l.up+i.val∉_; have hi := i.isLt; change i.val<2*(d*d) at hi; dsimp only [fp]; one_tour_bounds l
    · intro i hi; dsimp only [fp] at *; one_tour_bounds l
  let src := [reg 3 cp,field cp 11 (cp+96),field cp 0 m,field cp 1 d,field cp 2 l.bp,field cp 3 l.up,
    field cp 5 k,field cp 10 l.up,field cp 14 (l.desc+5*s.calls.length),field cp 15 (l.data+SlidePort.wordsUsed s.calls),
    field cp 16 s.calls.length]
  have body : Paid t D (fun u => SlideMemory.Known (passed cp xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit cp y) u ∧ Q u) cost := by
    apply child.widen _ _ le_rfl
    · intro u h
      have data : SlideMemory.Known (src++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      exact ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem data hit) (by slide_read_sources),h.2.2⟩
    · intro u h
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit) (by slide_read_sources),?_,h.2⟩
      exact known_of_mem h.1 (by simp [SlideTourFrame.output,r])
  have go := transaction _ bindings xs true fp cp s.ops s.peak x y D cost P Q (by dsimp [fp]; tour_arena_bounds l)
    le_rfl rfl (by
      intro v hv; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,3,5,10,14,15,16]:List ℕ).Nodup; decide) keepP safe keepQ body
  apply SlideInstall.keepPaid go (by intro j hi; dsimp only [D,fp,cp] at *; one_tour_bounds l)
  · intro u h
    let raw := [reg 3 fp,field fp 11 cp]++x.regs++[field fp 0 m,field fp 1 d,field fp 2 l.bp,
      field fp 10 l.up,field fp 5 k,field fp 10 l.up,field fp 14 (l.desc+5*s.calls.length),
      field fp 15 (l.data+SlidePort.wordsUsed s.calls),field fp 16 s.calls.length,field fp 12 s.ops,field fp 13 s.peak]
    have read : (Journal.entry (staged l B fuel n U s tag)).At u := fun _ hit => known_of_mem h.1 hit
    exact ⟨(show SlideMemory.Known raw u from Journal.read read (by slide_read_sources)),Journal.read read (by slide_read_sources),h.2⟩
  · intro u v h fr out
    have result := (known_append (callerExit fp s.ops s.peak true x y) [change l.up r.out.2] v).mpr ⟨out.1,out.2.1,trivial⟩
    have read := Journal.record (j := Journal.entry (staged l B fuel n U s tag)) (fun _ hit => known_of_mem h.1 hit) fr result
    refine ⟨Journal.read read ?_,out.2.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [D,fp,cp] at *; one_tour_bounds l

theorem oneV2 {m d k total} (o : Oracle) (t : Text) (l : Layout m d k total) (B : Mat m d)
    (fuel n : ℕ) (U : Change d) (s : Ledger) (top cost : ℕ) (space : moveFp l+96 ≤ top)
    (hit : SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total)
    (child : let r := C5.tour o B k U
      Paid (SlideVisitV2.tourText t) (SlideTourFrame.area l top) (SlideShort.WithHistory l (SlideTourFrame.inputs l B U s.calls) s.calls)
        (SlideShort.WithHistory l (SlideTourFrame.output l s.calls r) (s.calls++r.calls)) cost) :
    let v := SlideInner.view l B fuel top
    let r := C5.tour o B k U
    Paid (SlideVisitV2.oneTourText t) v.area (SlideFuel.marked v U s n) (SlideFuel.tagged v r.out (s.afterRun r) n) (156+cost) := by
  intro v r
  let f := loopFp l
  let E := SlideInner.loopArea l top
  let hist := s.calls++r.calls
  let input (b : Bool) (u : Memory) := SlideFuel.state v U s n u ∧ u 9=(b.toNat : ℤ)
  have e0 := hit.left
  have nc := e0.count; have dc := e0.data
  have n1 : hist.length ≤ total.length := hit.count
  have d1 : SlidePort.wordsUsed hist ≤ SlidePort.wordsUsed total := hit.data
  have load : Paid (.seq (SlideWorkspace.get 12 216) .skip) E (SlideShort.WithHistory l (returned l B fuel n s r) hist)
      (SlideFuel.tagged v r.out (s.afterRun r) n) (3+0) := by
    apply Paid.seq (g := SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)
    apply SlideInstall.keepPaid (SlideStraightCost.paid (loadField f 12 (s.ops+r.localOps) 216
      (by dsimp [f]; tour_arena_bounds l)) (ok := rfl))
    · intro i hi; dsimp only [E]; one_tour_bounds l
    · intro u h
      apply Journal.read (j := Journal.entry (returned l B fuel n s r)) (fun _ hit => known_of_mem h.1 hit)
      slide_read_sources
    · intro u z h fr out
      have all := Journal.record (j := Journal.entry (returned l B fuel n s r)) (fun _ mem => known_of_mem h.1 mem) fr out
      have read : SlideMemory.Known (SlideInner.payloadWords l B fuel r.out.2 hist (max s.peak r.peak)++
          [reg 216 (s.ops+r.localOps),reg 8 n,reg 9 r.out.1.toNat]) z := by
        apply Journal.read all
        slide_read_sources
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals one_tour_bounds l
      obtain ⟨body,info⟩ := (known_append _ _ _).mp read
      refine ⟨⟨⟨body,SlideDurable.keep fr ?_ h.2⟩,(scalar_holds ..).mp info.1,(scalar_holds ..).mp info.2.1⟩,?_⟩
      · intro i hi; one_tour_bounds l
      · cases tag : r.out.1 <;> simpa [tag] using (scalar_holds ..).mp info.2.2.1
  have branch (b : Bool) : Paid (SlideVisitV2.oneTourText t) E (input b) (SlideFuel.tagged v r.out (s.afterRun r) n) (156+cost) := by
    have spill : Paid (SlideWorkspace.put 12 216) E (input b) (SlideShort.WithHistory l (staged l B fuel n U s b) s.calls) 3 := by
      apply SlideInstall.keepPaid (SlideStraightCost.paid (store f 12 s.ops 216 (by decide)) (ok := rfl))
      · intro i hi; dsimp only [E,f] at *; one_tour_bounds l
      · intro u h; exact ⟨h.1.1.1.1,(scalar_holds ..).mpr h.1.2.1,trivial⟩
      · intro u z h fr out
        let S := [reg 8 n,reg 9 b.toNat]++SlideInner.payloadWords l B fuel U s.calls s.peak
        have source : SlideMemory.Known S u := (known_append _ _ _).mpr
          ⟨⟨(scalar_holds ..).mpr h.1.2.2,(scalar_holds ..).mpr h.2,trivial⟩,h.1.1.1⟩
        have all := Journal.record (j := Journal.entry S) (fun _ mem => known_of_mem source mem) fr out
        refine ⟨Journal.read all ?_,SlideDurable.keep fr ?_ h.1.1.2⟩
        · slide_read_sources
          all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
          all_goals dsimp only [f] at *; one_tour_bounds l
        · intro i hi; dsimp only [f] at *; one_tour_bounds l
    have run := spill.seq ((invokeText o (SlideVisitV2.tourText t) l B fuel n U s b top cost space hit child).seq load)
    exact run.widen (fun _ h => h) (fun _ h => h) (by omega)
  apply either (input false) (input true) _ (branch false) (branch true)
  intro u h; exact h.2.elim (fun z => Or.inl ⟨h.1,z⟩) (fun z => Or.inr ⟨h.1,z⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
