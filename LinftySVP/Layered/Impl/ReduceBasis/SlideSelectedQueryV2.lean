import LinftySVP.Layered.Impl.ReduceBasis.SlideAskV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleDomainV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortFinish
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourArena

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

/-- The real V2 provider is executed on the final projected plane. Its
matrix-dependent area and its extra charge both refer to that same plane. -/
theorem finalAsk {m d k} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (l : SlideShort.Layout m d k (C5.slide o B k).calls) (x : Low)
    (ad : SlideOracleV2.Admissible B) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    let r := C5.slide o B k
    let H := SlideShort.projected o B k
    Paid (SlideAskV2.ask s 0 5 20 21) (SlideAskV2.area s l.ask H 21)
      (SlideShort.WithHistory l (SlideShort.planes l o B++SlideShort.live l x B r) r.calls)
      (SlideShort.WithHistory l (SlideShort.afterAsk o B l x) (r.calls++[SlideHistory.record o H]))
      ((C5.query o H).work+SlideOracleV2.extra H+SlideAsk.overhead H (o H).out) := by
  intro r H
  have allowed : SlideOracleV2.Admissible H := SlideOracleV2.short_head_input o B ad k hq hk ex
  have go := SlideAskV2.paidAppend o s l.ask H allowed x 0 5 20 21 r.localOps r.peak l.desc l.data r.calls l.prior
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply SlideInstall.keepPaid go (fun _ h => h)
  · intro u h
    exact ⟨Journal.read (j := Journal.entry (SlideShort.planes l o B++SlideShort.live l x B r))
      (fun _ hit => known_of_mem h.1 hit) (by slide_read_sources),h.2⟩
  · intro u v h fr out
    let keep := SlideShort.planes l o B++SlideShort.sourceWords l B r.out
    have old : SlideMemory.Known keep u := by
      apply Journal.read (j := Journal.entry (SlideShort.planes l o B++SlideShort.live l x B r)) (fun _ hit => known_of_mem h.1 hit)
      slide_read_sources
    have safe : Safe (SlideAskV2.area s l.ask H 21) keep := by
      dsimp only [keep]; short_safe
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals simp only [SlideAskV2.area,SlideAskV2.oracleArea,SlideAsk.prepArea,SlideAsk.returnArea,SlideShort.Layout.ask,
        SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
      all_goals short_layout l
    exact ⟨(known_append _ _ _).mpr ⟨out.1,transport safe fr old⟩,out.2.2.2.2.1⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
