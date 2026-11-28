import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceFootprint

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort

def front : Text := .seq (seqs projectTexts) (seqs (SlideAsk.prepareTexts 0 5 20))
def back : Text := .seq (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))
  (.seq (seqs (SlideAsk.returnTexts 0 5 21)) (seqs (meterText::headTexts)))

theorem regroup (t : Text) : Grid.Link.Equiv (.seq front (.seq t back)) (basicSuffix t) := by
  let prep := SlideAsk.prepareTexts 0 5 20
  let restore := seqs (SlideAsk.returnTexts 0 5 21)
  let tail := seqs (meterText::headTexts)
  let report : Text := .seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode)
  change Grid.Link.Equiv (.seq (.seq (seqs projectTexts) (seqs prep)) (.seq t (.seq report (.seq restore tail))))
    (SlideLink.before projectTexts (.seq (SlideLink.before prep (.seq (.seq t report) restore)) tail))
  intro pc
  simp only [SlideLink.instructions,SlideLink.size,Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc]

/-- The projection and preparation put the actual projected matrix in the basic
seed at this cut. Both segments run in one window selected before the input memory. -/
theorem frontSeed {m d} (D : Mat m d) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let H := projected (@basicMV) D (half d)
    ∀ u, WithHistory l (live l low D r) r.calls u →
      ∃ w v j, Steps w front u v j ∧ Represents (ArrayAudit.facts (Rank.seed l.work H)) v := by
  intro l r H u hu
  obtain ⟨p,project⟩ := projectStage (@basicMV) D l low
  obtain ⟨q,prep⟩ := SlideAsk.prepare l.ask H low 0 5 20 r.localOps r.peak r.calls.length
    (by decide) (by decide) (by decide)
  let w := (p.join q).window
  obtain ⟨pf,qf⟩ := Budget.fits_join.mp (p.join q).fits_window
  obtain ⟨v₁,i,first,_,_,out⟩ := project w pf u hu
  have input : Known (SlideAsk.inputs l.ask H low 0 5 20 r.localOps r.peak r.calls.length) v₁ := by
    apply Journal.read (j := Journal.entry (planes l (@basicMV) D++live l low D r)) (fun _ hit => known_of_mem out.1 hit)
    slide_read_sources
  obtain ⟨v,j,second,_,_,ready⟩ := prep w qf v₁ input
  refine ⟨w,v,i+j,first.seq second,SlideAsk.ranked H l.work ?_⟩
  apply Journal.read (j := Journal.entry (SlideAsk.prepared l.ask H low 0 5 r.localOps r.peak r.calls.length))
    (fun _ hit => known_of_mem ready hit)
  slide_read_sources

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
