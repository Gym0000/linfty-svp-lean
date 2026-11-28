import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSlideStages
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCalledInner

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner StageContract

extract_short_stage startSpec from SlideVisitV2.inner using start

open private Call.wires from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSlideStages
private theorem regroup (t : Text) : Grid.Link.Equiv
    (.seq slideFront (.seq loopMarshal (.seq (SlideVisitV2.slideLoopText t) (restore false))))
    (SlideSelectedV2.slideText t) := by
  let mid := SlideVisitV2.slideLoopText t
  let pass := SlideInvoke.transferTexts Call.wires
  change Grid.Link.Equiv (.seq (seqs SlideInner.texts) (.seq (seqs pass) (.seq mid (restore false))))
    (SlideLink.before SlideInner.texts (.seq (SlideLink.before pass (.seq mid (restore false))) .skip))
  intro p
  simp only [SlideLink.instructions,SlideLink.size,Grid.Link.fragment_seq,Grid.Link.size_seq,
    Grid.Link.fragment_skip,List.append_nil,Nat.add_assoc]

theorem innerFixed_of_loop (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let n := bitsOfVolume D (half d)+1
    sourceFixed (SlideVisitV2.slideLoopText Mapped.basicCode) (Known (SlideInner.loopEntry l D n 1)) →
    sourceFixed (SlideSelectedV2.slideText Mapped.basicCode) (Known (childInputs l D)) := by
  intro l n inner
  let s := SlideOracleV2.basicProvider basic
  let top := SlideVisitV2.innerTop s l
  let t := SlideVisitV2.slideLoopText s.code
  obtain ⟨lo,hk,_⟩ := SlideOracleV2.half_range large
  have lhi : 257 < l.work := by short_layout l
  have gap : l.work+96 ≤ loopFp l := le_rfl
  have space : loopWork l ≤ top := le_max_left ..
  have base := loopSpec (@basicMV) s D l ad lo hk (basic_exact _)
  have front := startSpec (@basicMV) s D l ad lo hk (basic_exact _)
  have a := FixedPaid.fromPlaced front (fun {_ _ _ _} h st => slideFrontFixed l D
    (by have := ad.columns_le_rows; omega) (by omega) (show 0 < half d by omega) h st)
  have b := FixedPaid.fromPlaced (loopHead (@basicMV) t D l top _ space base) (by
    intro u v w j hu st
    have args : Known [reg 3 l.work,field l.work 11 (loopFp l)] u := by
      apply Journal.read (j := Journal.entry (SlideInner.prepared l D)) (fun _ hit => known_of_mem hu hit)
      slide_read_sources
    exact loopMarshalFixed lhi gap ((scalar_holds ..).mp args.1) ((scalar_holds ..).mp args.2.1) st)
  have c := FixedPaid.mk (loopBody (@basicMV) t D l top _ space base)
    (fun u hu => inner u ((known_append _ _ u).mp hu).1)
  have e := FixedPaid.fromPlaced (loopTail (@basicMV) t D l top _ space base) (by
    intro u v w j hu st
    have args : Known [reg 3 (loopFp l),field (loopFp l) 80 l.work] u := by
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem hu.1 hit)
      slide_read_sources
    exact restoreFixed false lhi (by omega) ((scalar_holds ..).mp args.1) ((scalar_holds ..).mp args.2.1) st)
  have run := a.seq (b.seq (c.seq e))
  exact (run.changePre (regroup Mapped.basicCode) (SlideVisitV2.inner (@basicMV) s D l ad lo hk (basic_exact _))
    (fun _ h => h)).fixed

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
