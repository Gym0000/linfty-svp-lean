import LinftySVP.Layered.Impl.ReduceBasis.SlideFundedTrajectory
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelMeasured
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualVisitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout low)

theorem countedLoopV2 {m d k qs} (o : Oracle) (t : Text) (l : Layout m d k qs) (B : Mat m d)
    (fuel top : ℕ) (U : Change d)
    (capacity : (C5.slideLoop o B k fuel U).calls.length ≤ qs.length ∧
      SlidePort.wordsUsed (C5.slideLoop o B k fuel U).calls ≤ SlidePort.wordsUsed qs)
    (cost : ℕ → Change d → Ledger → ℕ)
    (tours : SlideFuel.Measured o B k (view l B fuel top) (SlideVisitV2.oneTourText t) cost fuel U emptyLedger) :
    let r := C5.slideLoop o B k fuel U
    Paid (SlideVisitV2.slideLoopText t) (loopArea l top) (SlideMemory.Known (loopEntry l B fuel U))
      (SlideShort.WithHistory l (loopReturn l r) r.calls) (SlideFuel.total o B k cost fuel U emptyLedger+SlideLoopFrame.reserve d fuel) := by
  intro r
  let v := view l B fuel top
  have rounds := SlideFuel.sumPaid o B k v (SlideVisitV2.oneTourText t) cost fuel U emptyLedger tours
  have next := SlideStraightCost.paid (store (loopFp l) 12 r.localOps 216 (by decide))
    (show SlideStraightCost.price (SlideWorkspace.put 12 216)=some 3 from rfl)
  have last : Paid (.seq (SlideWorkspace.put 12 216) .skip) (loopArea l top)
      (SlideFuel.state v r.out (emptyLedger.afterRun r) 0) (SlideShort.WithHistory l (loopReturn l r) r.calls) (3+0) := by
    apply Paid.seq (g := SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)
    apply SlideInstall.keepPaid next (by intro j hi; loop_frame_bounds l)
    · intro u h
      obtain ⟨⟨pay,log⟩,ops,_⟩ := h
      exact ⟨pay.1,(scalar_holds ..).mpr (by simpa [emptyLedger,Ledger.afterRun] using ops),trivial⟩
    · intro u z h fr out
      obtain ⟨⟨pay,log⟩,_,_⟩ := h
      change SlideMemory.Known (payloadWords l B fuel r.out (emptyLedger.afterRun r).calls (emptyLedger.afterRun r).peak) u at pay
      simp only [emptyLedger,Ledger.afterRun,List.nil_append,Nat.zero_max] at pay log
      have all := Journal.record (j := Journal.entry (payloadWords l B fuel r.out r.calls r.peak)) (fun _ hit => known_of_mem pay hit) fr out
      refine ⟨Journal.read all (by loop_frame_reads l),SlideDurable.keep fr ?_ log⟩
      intro i hi
      simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
      -- The loop log has this concrete outer arena's capacity.
      change r.calls.length ≤ qs.length ∧ SlidePort.wordsUsed r.calls ≤ SlidePort.wordsUsed qs at capacity
      loop_frame_bounds l
  have go := SlideLink.paid enterLoop _ (startLoop l B fuel top U) (rounds.seq last)
  exact go.widen (fun _ h => h) (fun _ h => h) (by
    simp only [r,enterFee,SlideLoopFrame.reserve,SlideLoopFrame.wrapper]; omega)

theorem wrapCountedV2 {m d k} (o : Oracle) (t : Text) (B : Mat m d)
    (l : Layout m d k (C5.slide o B k).calls) (top loopFee : ℕ) (space : loopWork l ≤ top)
    (loop : let f := bitsOfVolume B k+1
      let r := C5.slideLoop o B k f 1
      Paid t (loopArea l top) (SlideMemory.Known (loopEntry l B f 1))
        (SlideShort.WithHistory l (loopReturn l r) r.calls) loopFee) :
    let R := C5.slide o B k
    let f := bitsOfVolume B k+1
    let r := C5.slideLoop o B k f 1
    Paid (SlideCalls.invoke t [(0,0),(1,1),(2,2),(3,10),(5,5),(9,18),(10,10)]) (SlideShort.childArea l top) (SlideMemory.Known (prepared l B))
      (SlideShort.WithHistory l (SlideShort.childWords R l) R.calls) (91+loopFee+63) := by
  intro R f r
  let fp := l.work
  let cp := loopFp l
  let xs := loopWires l f
  let E := SlideShort.childArea l top
  let keep := [field fp 12 (initialDebit B k),field fp 13 (width B+bitsOfVolume B k),field fp 17 0]
  let stays := savedWords fp cp low++keep
  let I := loopEntry l B f (1 : Change d)
  let K := loopReturn l r++stays
  have hf : 257<fp := by dsimp [fp]; short_layout l
  have gap : fp+96 ≤ cp := le_rfl
  have cap : r.calls=R.calls := by change _=(C5.slide o B k).calls; rw [slideModel]
  have legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11 := by
    intro a ha; simp only [xs,loopWires,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have uniq : (xs.map Wire.dst).Nodup := by change ([0,1,2,3,5,9,10,14,15,16]:List ℕ).Nodup; decide
  have init := SlideInvoke.prepare fp cp low xs hf gap legal uniq
  let input := [reg 3 fp,field fp 11 cp]++low.regs++
    [field fp 0 m,field fp 1 d,field fp 2 l.bp,field fp 10 l.up,field fp 5 k,field fp 18 f,
      field fp 10 l.up,field fp 14 l.desc,field fp 15 l.data,field fp 16 0]
  let passed := [reg 3 cp,field cp 11 (loopWork l),field cp 0 m,field cp 1 d,field cp 2 l.bp,field cp 3 l.up,
    field cp 5 k,field cp 9 f,field cp 10 l.up,field cp 14 l.desc,field cp 15 l.data,field cp 16 0]
  change PaidRule _ _ input (passed++savedWords fp cp low) 91 at init
  have first : Paid (seqs (transferTexts xs)) E (SlideMemory.Known (prepared l B)) (SlideMemory.Known (I++stays)) 91 := by
    apply SlideInstall.keepPaid init (by intro j hi; dsimp [E,cp] at *; inner_call_bounds l)
    · intro u h
      apply Journal.read (j := Journal.entry (prepared l B)) (fun _ hit => known_of_mem h hit)
      slide_read_sources
    · intro u v h fr out
      let J := Journal.entry (prepared l B)
      apply Journal.read (Journal.record (j := J) (fun _ hit => known_of_mem h hit) fr out)
      slide_read_sources
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals dsimp only [fp,cp] at *; inner_call_bounds l
  have actual : Paid t E (SlideMemory.Known (I++stays)) (SlideShort.WithHistory l K r.calls)
      loopFee := by
    apply SlideInstall.keepPaid loop (by intro j hi; dsimp [E]; inner_call_bounds l) (fun u h => ((known_append _ _ u).mp h).1)
    intro u v h fr out
    have safe : Safe (loopArea l top) stays := by
      simp only [stays,savedWords,Low.fields,keep,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals apply (park_scalar ..).mpr; dsimp only [fp,cp] at *; inner_call_bounds l
    exact ⟨(known_append _ _ _).mpr ⟨out.1,transport safe fr ((known_append _ _ _).mp h).2⟩,out.2⟩
  let report := loopReport l r
  have back := resume false fp cp (initialDebit B k) (width B+bitsOfVolume B k) hf gap low report
  have last : Paid (seqs (resumeTexts false)) E (SlideShort.WithHistory l K r.calls)
      (SlideShort.WithHistory l (SlideShort.childWords R l) R.calls) 63 := by
    apply SlideInstall.keepPaid back (by intro j hi; dsimp [E,fp] at *; inner_call_bounds l)
    · intro u h
      apply Journal.read (j := Journal.entry K) (fun _ hit => known_of_mem h.1 hit)
      slide_read_sources
    · intro u v h fr out
      have written := Journal.record (j := Journal.entry K) (fun _ hit => known_of_mem h.1 hit) fr out
      refine ⟨?_,?_⟩
      · have direct : SlideMemory.Known [reg 3 fp,change l.up r.out,field fp 12 (initialDebit B k+r.localOps),
            field fp 13 (max (width B+bitsOfVolume B k) r.peak),field fp 14 (l.desc+5*r.calls.length),
            field fp 15 (l.data+SlidePort.wordsUsed r.calls),field fp 16 r.calls.length,field fp 17 0] v := by
          apply Journal.read written
          slide_read_sources
          all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
          all_goals dsimp only [fp] at *; inner_call_bounds l
        have value : R.out=r.out := rfl
        have ops : R.localOps=initialDebit B k+r.localOps := rfl
        have peak : R.peak=max (width B+bitsOfVolume B k) r.peak := rfl
        change SlideMemory.Known ([reg 3 fp,change l.up R.out]++(SlideShort.report R l).fields fp) v
        simpa only [SlideShort.report,Report.fields,value,ops,peak,Layout.rp,Layout.zp,List.cons_append,List.nil_append,←cap] using direct
      · apply (congrArg (fun xs => SlideDurable.Packed v xs l.desc l.data) cap).mp
        apply SlideDurable.keep fr _ h.2
        intro j hj
        simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,cap] at hj
        dsimp only [fp,R] at *; inner_call_bounds l
  have p := SlideLink.paid (transferTexts xs) _ first (actual.seq last)
  exact p.widen (fun _ h => h) (fun _ h => h) (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
