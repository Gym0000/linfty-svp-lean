import LinftySVP.Layered.Impl.ReduceBasis.SlideShortCallerV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOraclePortsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort

def outerLimit {m d k qs} (o : Oracle) (s : SlideOracleV2.Interface o) (l : Layout m d k qs) (B : Mat m d) :=
  max (LLL.limit l.work m d) (max (SlideBlock.limit l.work m d k)
    (max (l.work+2*(m*k)) (s.area l.work (projected o B k)).hi))


theorem suffixV2 {m d k} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (l : Layout m d k (C5.slide o B k).calls) (x : Low) (ad : SlideOracleV2.Admissible B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    let r := C5.slide o B k
    let q := C5.query o (projected o B k)
    let t := seqs (projectTexts++[SlideAskV2.ask s 0 5 20 21,meterText]++headTexts)
    Paid t (parentArea l.fp (outerLimit o s l B)) (WithHistory l (live l x B r) r.calls)
      (WithHistory l (resultWords l (C5.shortVia o B k)) (C5.shortVia o B k).calls)
      (projectionCharge l B r.out+q.work+SlideOracleV2.extra (projected o B k)+suffixCost o B l) := by
  intro r q t
  let E := parentArea l.fp (outerLimit o s l B)
  have top₁ : LLL.limit l.work m d ≤ outerLimit o s l B := le_max_left ..
  have top₂ : SlideBlock.limit l.work m d k ≤ outerLimit o s l B := (le_max_left ..).trans (le_max_right ..)
  have top₃ : max (l.work+2*(m*k)) (s.area l.work (projected o B k)).hi ≤ outerLimit o s l B :=
    (le_max_right ..).trans (le_max_right ..)
  have workEnd : l.work ≤ outerLimit o s l B := (show l.work ≤ l.work+2*(m*k) by omega).trans ((le_max_left ..).trans top₃)
  have work0 : l.work+2*(m*k) ≤ outerLimit o s l B := (le_max_left ..).trans top₃
  have own (i : ℕ) : i ∈ E ↔ (3 ≤ i ∧ i < 257) ∨ (l.fp ≤ i ∧ i < outerLimit o s l B) := by simp [E,parentArea]
  have proj := SlideInstall.keepPaid (projectStage o B l x) (E := E) (by
    intro i hi; rw [own]; short_project_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have ask := SlideInstall.keepPaid (finalAsk o s B l x ad hq hk ex) (E := E) (by
    intro i hi; rw [own]
    simp only [SlideAskV2.area,SlideAskV2.oracleArea,SlideAsk.prepArea,SlideAsk.returnArea,SlideShort.Layout.ask,
      SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi
    short_layout l) (fun _ h => h) (fun _ _ _ _ h => h)
  have last := SlideInstall.keepPaid (finishPaid o B l x) (E := E) (by
    intro i hi; rw [own]
    simp only [finishArea,feeWrites,meterWrites,headArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico] at hi
    short_layout l) (fun _ h => h) (fun _ _ _ _ h => h)
  have joined := SlideLink.paid projectTexts _ proj (ask.seq last)
  exact joined.widen (fun _ h => h) (fun _ h => h) (by dsimp [suffixCost,q,r]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSelectedV2
