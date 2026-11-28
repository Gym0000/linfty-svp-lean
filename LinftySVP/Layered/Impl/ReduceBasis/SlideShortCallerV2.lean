import LinftySVP.Layered.Impl.ReduceBasis.SlideSelectedQueryV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideShort

def slideText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.slide s) t
def called {o : Oracle} (s : SlideOracleV2.Interface o) :=
  SlideCalls.invoke (slideText s.code) [(0,0),(1,1),(2,2),(5,5),(10,18)]

def Inner {m d k} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (l : SlideShort.Layout m d k (C5.slide o B k).calls) (top fee : ℕ) :=
  let r := C5.slide o B k
  Paid (slideText s.code) (childArea l top) (SlideMemory.Known (childInputs l B))
    (WithHistory l (childWords r l) r.calls) fee

theorem innerCall {m d k} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (l : Layout m d k (C5.slide o B k).calls) (top fee : ℕ) (body : Inner o s B l top fee) :
    let r := C5.slide o B k
    Paid (called s) (parentArea l.fp (max top (l.work+96))) (SlideMemory.Known (openingOut l B))
      (WithHistory l (live l low B r) r.calls) (79+fee+63) := by
  intro r
  let E := parentArea l.fp (max top (l.work+96))
  let stays := basis l.bp B::SlideShort.parked l
  let returned := childWords r l++stays
  have first := SlideInstall.keepPaid (enter l B) (E := E)
    (by intro i hi; change i∈parentArea _ _; short_call_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have middle : Paid (slideText s.code) E (SlideMemory.Known (childInputs l B++SlideShort.parked l))
      (WithHistory l returned r.calls) fee := by
    apply SlideInstall.keepPaid body (E := E) (by intro i hi; change i∈parentArea l.fp (max top (l.work+96)); short_call_bounds l)
      (fun u h => ((known_append _ _ u).mp h).1)
    intro u v hu fr got
    have kept : SlideMemory.Known stays u := by
      apply Journal.read (j := Journal.entry (childInputs l B++SlideShort.parked l)) (fun _ hit => known_of_mem hu hit)
      slide_read_sources
    have safe : Safe (childArea l top) stays := by
      simp only [stays,SlideShort.parked,fixedFields,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals short_call_bounds l
    exact ⟨(known_append _ _ _).mpr ⟨got.1,transport safe fr kept⟩,got.2⟩
  have last : Paid (seqs (resumeTexts false)) E (WithHistory l returned r.calls)
      (WithHistory l (live l low B r) r.calls) 63 := by
    have go := resume false l.fp l.work 0 0 l.high (by short_layout l) low (report r l)
    apply SlideInstall.keepPaid go (by intro i hi; change i∈parentArea _ _; short_call_bounds l)
    · intro u h
      apply Journal.read (j := Journal.entry returned) (fun _ hit => known_of_mem h.1 hit)
      slide_read_sources
    · intro u v h fr out
      have after := Journal.record (j := Journal.entry returned) (fun _ hit => known_of_mem h.1 hit) fr out
      refine ⟨?_,SlideDurable.keep fr ?_ h.2⟩
      · apply Journal.read after
        simp only [live,Report.parent,report,Nat.zero_add,Nat.zero_max,returnedLow,Bool.false_eq_true,ite_false] at *
        slide_read_sources
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals short_call_bounds l
      · intro i hi
        simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
        short_call_bounds l
  have go := SlideLink.paid enterTexts _ first (middle.seq last)
  exact go.widen (fun _ h => h) (fun _ h => h) (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
