import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortQuery
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortLocalRule

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Primal
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort RuleReplay PointerChart
open private SlideAskV2.payOracle from LinftySVP.Layered.Impl.ReduceBasis.SlideAskV2

private def commitRow : Row := [(8,PointerChart.frame 0),(271,⟨.address,.any,false⟩)]
private def commitText := seqs (SlideAsk.returnTexts 0 1 18)
private def commitTree : PointerChart.Tree := eval% (PointerChart.candidate commitText commitRow)

private theorem commitFixed {m d} (B : Mat m d) (z : Coeff d) (x : Low)
    (fp rp dst p ops old pk fee peak cnt : ℕ) (hr : Apart fp rp 5) (data : Apart fp dst (d+2*(m*d)))
    (hf : 257 < fp) (gap : rp+5 ≤ dst) :
    Fields.FixedRule commitText (SlideAsk.returnArea fp rp 18)
      (SlideAsk.returnArgs B z x fp rp dst p ops old pk fee peak cnt 0 1)
      (SlideAsk.returned B z x fp rp dst ops old pk fee peak cnt 18) := by
  let src := SlideAsk.returnArgs B z x fp rp dst p ops old pk fee peak cnt 0 1
  have plain := SlideAsk.commit B z x fp rp dst p ops old pk fee peak cnt 0 1 18 hr data hf gap
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨plain,?_⟩
  obtain ⟨b,run⟩ := plain
  intro u hu
  obtain ⟨y,j,path,_,_,_⟩ := run b.window b.fits_window u hu
  have vals : Known [reg 8 fp,field fp 14 rp] u := by
    apply Journal.read (j := Journal.entry src) (fun _ hit => known_of_mem hu hit)
    dsimp only [src]; slide_read_sources
  obtain ⟨base,ptr⟩ := (by simpa [reg,field] using vals : u 8=(fp:ℤ) ∧ u (fp+14)=(rp:ℤ))
  have entry : Row.Holds fp commitRow u := Call.registerFieldRow (floor := .address) hf (by decide) base ptr
    (by change (258:ℤ)≤rp; have := hr.high; omega)
  change Steps b.window commitText u y j at path
  rw [Executed.of_steps path]
  exact borrowedFixed (T := commitTree.read) hf (by decide +kernel) (by decide +kernel)
    (show Row.Holds fp (commitTree.read 0) u from entry) path _ rfl rfl _ (At.self _)

theorem ask {o : Oracle} (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} {m d} (a : SlideAsk.Layout m d)
    (B : Mat m d) (vst : Moves.CheckedVisit s hi B) (x : Low) (old pk cnt : ℕ) :
    let child := o B
    let q := C5.query o B
    Tours.FixedRule (SlideAskV2.ask s 0 1 2 18) (SlideAskV2.area s a B 18)
      (SlideAsk.inputs a B x 0 1 2 old pk cnt)
      (SlideAsk.returned B child.out x a.fp a.rp a.dst child.work old pk q.localOps q.peak cnt 18)
      ((q.work+SlideOracleV2.extra B)+SlideAsk.overhead B child.out) := by
  intro child q
  have gap := a.order
  have room : SlideQuery.Room a.rp a.dst a.work d := ⟨(a.header.high),gap,by have := a.payload.ending; omega⟩
  have oracle : Tours.FixedRule (SlideQueryV2.code s) (SlideQueryV2.area s a.rp a.dst a.work B)
      (SlideAsk.callRegs a.rp a.dst a.work m d++(SlideAsk.rankRegs a.work m d++[SlideMemory.basis a.work B]))
      (SlideAsk.rawResult o B a.rp a.dst a.work) (((C5.query o B).work+SlideOracleV2.extra B)+SlideQuery.overhead B (o B).out) := by
    replay_short_instance (SlideAskV2.payOracle o s B vst.admissible a.rp a.dst a.work room)
      replacing [Paid => @FixedPaid,PaidRule => @Tours.FixedRule,Paid.widen => @Tours.widen]
      calls [SlideQueryV2.paid => (Query.query s B vst a.rp a.dst a.work room)]
  have commit := commitFixed B child.out x a.fp a.rp a.dst a.work child.work old pk q.localOps q.peak cnt
    a.header.toApart a.payload.toApart a.high gap
  replay_short_instance (SlideAskV2.paid o s a B vst.admissible x 0 1 2 18 old pk cnt
      (by decide) (by decide) (by decide) (by decide) (by decide))
    replacing [Paid => @FixedPaid,PaidRule => @Tours.FixedRule,Fragment => @Sweeps.FixedFrag,SlideMemory.Rule => @Fields.FixedRule,
      SlideAsk.paidPrepare => @Fields.prepareAsk,SlideInstall.keepPaid => @Invoke.keepPaid,
      SlideMemory.startPaid => @Fields.start,SlideMemory.advancePaid => @Fields.advance,SlideLink.paid => @Sweeps.linked,
      SlideStraightCost.paid => @Sweeps.price]
    calls [SlideAskV2.payOracle => oracle,SlideAsk.commit => commit]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Primal
