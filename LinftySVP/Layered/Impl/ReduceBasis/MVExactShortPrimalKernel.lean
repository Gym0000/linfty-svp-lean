import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPrimalAsk
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortInstallPointers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Primal
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlidePrimal SlideInvoke RuleReplay StageContract PointerChart
open private SlidePrimalV2.askKernel SlidePrimalV2.install from LinftySVP.Layered.Impl.ReduceBasis.SlideChosenPrimalV2

private def openTree : PointerChart.Tree := eval% (PointerChart.candidate SlideCalls.enterNested (fieldRow []))

replay_short_rule enter from SlideNested.enter replacing [PaidRule => Tours.FixedRule] := by
  intro fp hf
  apply FixedPaid.fromPlaced (SlideNested.enter fp hf)
  intro u v w j before st
  apply borrowedFixed (T := openTree.read) hf (by decide +kernel) (by decide +kernel) _ st
  exact fieldRowHolds hf [] before (by simp)

extract_short_stage askSpec from SlidePrimalV2.askKernel using arr
extract_short_stage coreSpec from SlidePrimalV2.install using callee

private theorem first {m d old} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ}
    (B : Mat m d) (l : Layout m d old) (vst : Moves.CheckedVisit s hi B) :
    let q := C5.query o B
    FixedPaid (seqs [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18]) (SlidePrimalV2.writeArea s l B)
      (entry l B) (fun u => Known (afterAsk o B l) u ∧ SlideDurable.Packed u (old++[SlideHistory.record o B]) l.desc l.data)
      (26+(q.work+SlideOracleV2.extra B+SlideAsk.overhead B (o B).out)+0) := by
  have record := askSpec o s B l vst.admissible
  have arr := FixedPaid.mk record (fixed := fun u h => (ask s l.ask B vst SlideShort.low 0 0 old.length).fixed u h.1)
  replay_short_instance (SlidePrimalV2.askKernel o s B l vst.admissible)
    replacing [Paid => @FixedPaid,PaidRule => @Tours.FixedRule,Fragment => @Sweeps.FixedFrag,
      SlideInstall.keepPaid => @Invoke.keepPaid,SlideNested.enter => @enter,Paid.seq => @Tours.seq,
      SlideSwitch.skip => @Sweeps.skip,SlideStraightCost.paid => @Sweeps.price,Paid.widen => @Tours.widen]
    calls [SlideAskV2.paidAppend => arr]

private theorem second {m d old} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (l : Layout m d old)
    (positive : 0 < d) :
    FixedPaid (SlideCalls.invoke SlideProgram.install request) (SlidePrimalV2.writeArea s l B)
      (fun u => Known (afterAsk o B l) u ∧ SlideDurable.Packed u (old++[SlideHistory.record o B]) l.desc l.data)
      (SlidePrimal.result o B l) (79+installationFee o B l+63) := by
  have checked := FixedPaid.mk (coreSpec o s B l) (fixed := by
    intro u h
    apply installFixed l.child (childArgs o B) (l.rp+5) (l.zp+d+2*(m*d)) (old.length+1) positive u
    simp [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,SlidePlacedInstall.inputFields,SlideFrame.memoryFields,
      SlidePrimal.Layout.child,childArgs,passed,wires,Wire.output] at h ⊢
    tauto)
  replay_short_instance (SlidePrimalV2.install o s B l)
    replacing [Paid => @FixedPaid,SlideInvoke.transaction => @Invoke.transaction,SlideInstall.keepPaid => @Invoke.keepPaid]
    calls [] stages [callee => checked]

theorem run {m d hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (B : Mat m d)
    (l : Layout m d hist) (vst : Moves.CheckedVisit s hi B) :
    FixedPaid (SlidePrimalV2.text s.code) (SlidePrimalV2.writeArea s l B) (entry l B) (SlidePrimal.result o B l)
      (SlidePrimal.fee o B l+SlideOracleV2.extra B) := by
  have rest := second o s B l vst.admissible.positive
  replay_short_instance (SlidePrimalV2.run o s B l vst.admissible)
    replacing [Paid => @FixedPaid,Fragment => @Sweeps.FixedFrag,SlideStraightCost.paid => @Sweeps.price,
      SlideSwitch.skip => @Sweeps.skip,SlideLink.paid => @Sweeps.linked,Paid.seq => @Tours.seq,Paid.widen => @Tours.widen]
    calls [SlidePrimalV2.askKernel => (first o s B l vst),SlidePrimalV2.install => rest]

replay_short_rule atVisit from SlideVisitV2.primal replacing [Paid => FixedPaid,SlideVisitV2.Visit => Moves.CheckedVisit] := by
  intro m d hist o s hi B l vst
  exact (run o s B l vst).recover (SlideVisitV2.primal o s B l vst.toVisit) (fun _ h => h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Primal
