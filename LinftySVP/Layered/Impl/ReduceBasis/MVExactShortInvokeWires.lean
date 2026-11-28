import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedStraight
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCalledShell
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortStageContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Invoke
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory ConditionBank SlideInvoke PointerChart StageContract

private def regs (fp cp : ℕ) (u : Memory) := u 3=(fp:ℤ) ∧ u 151=(cp:ℤ)
private def ops (w : Wire) : Ops := [.const 155 w.src,.add 155 3 155,.load 152 155,
  .const 155 w.dst,.add 155 151 155,.store 155 152]

private theorem wireFixed {fp cp : ℕ} (hf : 257 < fp) (hc : 257 < cp) (w : Wire) :
    FixedPiece w.text (regs fp cp) (regs fp cp) := by
  have eq : Grid.Link.Equiv (Layered.block (ops w)) w.text := by intro pc; rfl
  apply FixedPiece.congr eq
  apply FixedPiece.block _ _ _ (by simp [ops,Named.Op.lower])
  intro u h
  obtain ⟨base,child⟩ := h
  have p : ((fp:ℤ)+w.src).toNat=fp+w.src := by omega
  have q : ((cp:ℤ)+w.dst).toNat=cp+w.dst := by omega
  have fixedP := ConditionBank.high (n := fp+w.src) (by omega)
  have fixedQ := ConditionBank.high (n := cp+w.dst) (by omega)
  simp [fixedOps,ops,evalBlock,FixedAccess,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,regs,base,child,p,q,fixedP,fixedQ,
    show 3≠cp+w.dst by omega,show 151≠cp+w.dst by omega]

theorem wiresFixed {fp cp : ℕ} (hf : 257 < fp) (hc : 257 < cp) (xs : List Wire) :
    FixedPiece (seqs (xs.map Wire.text)) (regs fp cp) (regs fp cp) := by
  induction xs with
  | nil => exact FixedPiece.skip _
  | cons x xs ih => exact (wireFixed hf hc x).seq ih

private def headRow : Row := [(3,PointerChart.frame 0),(268,⟨.scratch,.any,false⟩)]
private def endRow : Row := [(151,PointerChart.frame 0)]
private def decideTable (t : Text) (s : Row) :=
  let a := inferBorrowed (fragment ctl (lowered t) 0) s
  PointerChart.pack a a.size.size 0 1
private def preTree : PointerChart.Tree := eval% (decideTable (seqs prelude) headRow)
private def endTree : PointerChart.Tree := eval% (decideTable (seqs switchTexts) endRow)

extract_short_stage preSpec from SlideInvoke.prepare using first
extract_short_stage passSpec from SlideInvoke.prepare using pass
extract_short_stage switchSpec from SlideInvoke.prepare using endAt

theorem prepareFixed (fp cp : ℕ) (x : Low) (xs : List Wire) (hf : 257 < fp) (sep : fp+96 ≤ cp)
    (legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11) (unique : (xs.map Wire.dst).Nodup) :
    sourceFixed (seqs (transferTexts xs)) (Known (initial fp cp x xs)) := by
  have hc : 257 < cp := by omega
  have p := FixedPaid.fromPlaced (preSpec fp cp x xs hf sep legal unique) (by
    intro u v w j hu st
    have core := ((known_append _ _ _).mp hu).1
    have base := (scalar_holds ..).mp core.1
    have cur := (scalar_holds ..).mp core.2.1
    apply borrowedFixed (T := preTree.read) hf (by decide +kernel) (by decide +kernel) _ st
    exact Call.registerFieldRow (floor := .scratch) hf (by decide) base cur (by change (fp:ℤ)+96≤cp; omega))
  have m := FixedPaid.mk (spec := (passSpec fp cp x xs hf sep legal unique)) (fixed := by
    intro u hu
    have bank := ((known_append _ _ _).mp ((known_append _ _ _).mp hu).1).1
    exact (wiresFixed hf hc xs).toSource u ⟨(scalar_holds ..).mp bank.1,(scalar_holds ..).mp bank.2.1⟩)
  have e := FixedPaid.fromPlaced (switchSpec fp cp x xs hf sep legal unique) (by
    intro u v w j hu st
    apply borrowedFixed (T := endTree.read) hc (by decide +kernel) (by decide +kernel) _ st
    exact Call.registerFrameRow hc (by decide) ((scalar_holds ..).mp ((known_append _ _ _).mp hu).1.1))
  exact (p.before (m.seq e)).fixed

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Invoke
