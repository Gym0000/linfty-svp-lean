import LinftySVP.Layered.Impl.ReduceBasis.SlideTrajectoryV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort SlideSelectedV2
open ArrayAudit (facts)

noncomputable def selectedSteps {m d} (o : Oracle) (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :=
  let l := canonical o a fp hp
  let H := projected o a.basis a.k
  249 + innerCharge o a.basis l + projectionCharge l a.basis (C5.slide o a.basis a.k).out +
    ((C5.query o H).work + SlideOracleV2.extra H) + suffixCost o a.basis l

/-- The same physical shortVia run returns the model ledger and both cursors for every
completion of the canonical seed. The numerical bound here includes all selected advances. -/
theorem physical {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (a : SlidePort.Args m d)
    (fp : ℕ) (hf : 257<fp) (ad : SlideOracleV2.Admissible a.basis) (hq : 2≤d-a.k) (hk : d-a.k≤a.k)
    (ex : ExactUpTo o a.k) :
    let l := canonical o a fp hf
    let r := C5.shortVia o a.basis a.k
    let top := max (max (innerTop s l) (l.work+96)) (outerLimit o s l a.basis)
    Paid (MV.ChildText.short s.code) (parentArea fp top) (Represents (facts (SlidePort.seed fp a .shortVia)))
      (WithHistory l (resultWords l r) r.calls) (selectedSteps o a fp hf) := by
  let l := canonical o a fp hf
  let r := C5.slide o a.basis a.k
  let innerEnd := max (innerTop s l) (l.work+96)
  let top := max innerEnd (outerLimit o s l a.basis)
  have child := innerCall o s a.basis l (innerTop s l) (innerCharge o a.basis l) (inner o s a.basis l ad hq hk ex)
  let E := parentArea fp top
  have outer : outerLimit o s l a.basis≤top := le_max_right ..
  have topWork : l.work≤outerLimit o s l a.basis := (show l.work≤l.work+2*(m*a.k) by omega).trans
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have se : fp+96 ≤ top := (show l.fp+96 ≤ l.work by short_layout l).trans (topWork.trans outer)
  have first := SlideInstall.keepPaid (opening o a fp hf) (E := E) (by
    intro i hi; simp [E,parentArea,openingArea,SlideFrame.area,SlideFrame.regs,SlideCalls.frameWords,show ctl=256 from rfl] at *; omega)
    (fun _ h => h) (fun _ _ _ _ h => h)
  have middle := SlideInstall.keepPaid child (E := E) (by
    intro i hi; change i∈parentArea fp innerEnd at hi; have := (le_max_left innerEnd (outerLimit o s l a.basis)); simp [E,parentArea] at *; omega)
    (fun _ h => h) (fun _ _ _ _ h => h)
  have last := SlideInstall.keepPaid (suffixV2 o s a.basis l low ad hq hk ex) (E := E) (by
    intro i hi; change i∈parentArea fp (outerLimit o s l a.basis) at hi; simp [E,parentArea] at *; omega)
    (fun _ h => h) (fun _ _ _ _ h => h)
  have go := SlideLink.paid openingTexts _ first (middle.seq last)
  apply go.widen (fun _ h => h) (fun _ h => h)
  let H := projected o a.basis a.k
  let q := (C5.query o H).work
  let adv := SlideOracleV2.extra H
  let suffix := suffixCost o a.basis l
  let pr := projectionCharge l a.basis r.out
  let cost := innerCharge o a.basis l
  change 107+(79+cost+63+(pr+q+adv+suffix)) ≤ 249+cost+pr+(q+adv)+suffix
  omega

theorem within_of_steps {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (k fp : ℕ)
    (ad : SlideOracleV2.Admissible B) (hq : 2≤d-k) (hk : d-k≤k) (ex : ExactUpTo o k) (hf : 257<fp)
    (paid : selectedSteps o (SlideOracleV2.shortArgs B k) fp hf ≤ (C5.shortVia o B k).work) :
    SlideOracleV2.ShortWithin s fp B k := by
  let a := SlideOracleV2.shortArgs B k
  let l := canonical o a fp hf
  obtain ⟨b,run⟩ := physical o s a fp hf ad hq hk ex
  refine ⟨max (max (innerTop s l) (l.work+96)) (outerLimit o s l B),{b with steps := selectedSteps o a fp hf},fun w fit u entry => ?_⟩
  obtain ⟨v,j,path,steps,frame,out⟩ := run w fit u entry
  obtain ⟨ptr,dst,result,rp,zp⟩ := readResult l _ out
  exact ⟨v,j,path,steps,steps.trans paid,frame,ptr,dst,result,rp,zp⟩

/-- Initial and final fees remaining for the volume and projection alone. -/
noncomputable def availableAfterProduct {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) :=
  (SlideInner.initialDebit B k-SlideInner.admin B k) +
    (arithmeticFee (SlideShort.measure o B k) -
      (SlideOracleV2.extra (projected o B k)+(249+suffixCost o B l)+productAllowance o B k))

theorem settle {m d} (o : Oracle) (a : SlidePort.Args m d) (fp : ℕ) (hf : 257<fp)
    (tours : let B := a.basis
      let n := SlideInner.bitsOfVolume B a.k+1
      let l := canonical o a fp hf
      SlideFuel.total o B a.k (tourCharge o B l) n 1 SlideInner.emptyLedger ≤ (C5.slideLoop o B a.k n 1).work)
    (numeric : let l := canonical o a fp hf
      SlideBudget.actual (SlideInner.volumePath l a.basis)+SlideBudget.actual (projectionPath l (transformed o a.basis a.k)) ≤
        availableAfterProduct o a.basis l) :
    selectedSteps o a fp hf ≤ (C5.shortVia o a.basis a.k).work := by
  let B := a.basis
  let k := a.k
  let l := canonical o a fp hf
  let n := SlideInner.bitsOfVolume B k+1
  let r := C5.slide o B k
  let H := projected o B k
  let q := (C5.query o H).work
  let f := arithmeticFee (SlideShort.measure o B k)
  let adv := SlideOracleV2.extra H
  let booked := 249+suffixCost o B l
  let prod := productAllowance o B k
  let vol := SlideBudget.actual (SlideInner.volumePath l B)
  let pr := SlideBudget.actual (projectionPath l (transformed o B k))
  let ps := SlideBudget.actual (productPath l B r.out)
  let init := SlideInner.initialDebit B k
  let admin := SlideInner.admin B k
  let cost := SlideFuel.total o B k (tourCharge o B l) n 1 SlideInner.emptyLedger
  let fuel := (C5.slideLoop o B k n 1).work
  have balance := SlideOracleV2.short_balance o B l
  change r.work+(q+adv)+booked+(f-(adv+booked))=(C5.shortVia o B k).work at balance
  have keep := finalReserve o B l
  change adv+booked+prod+_ ≤ f at keep
  have product := productFunded o B l
  change ps ≤ prod at product
  change vol+pr ≤ (init-admin)+(f-(adv+booked+prod)) at numeric
  change cost ≤ fuel at tours
  have iroom := SlideInner.admin_room B k
  have adm : admin ≤ init := by dsimp only [admin,SlideInner.admin,init]; omega
  have bill : r.work=init+fuel := by
    change (C5.slide o B k).work=_
    rw [C5.slide,work_bind]
    exact congrArg (·+fuel) (by simp [C5.arithmetic,Run.work,init,SlideInner.initialDebit,SlideInner.bitsOfVolume])
  have sum : selectedSteps o a fp hf=booked+(q+adv)+cost+admin+vol+ps+pr := by
    let meter := SlideNested.debitTime B
    let ident := SlideGram.identityFee d
    let ctrl := SlideLoopFrame.reserve d n
    let suffix := suffixCost o B l
    change 249+(26+(vol+(meter+(ident+0)))+(91+(cost+ctrl)+63))+(ps+pr)+(q+adv)+suffix =
      (249+suffix)+(q+adv)+cost+(26+meter+ident+ctrl+154)+vol+ps+pr
    omega
  rw [sum]
  change _ ≤ (C5.shortVia o B k).work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
