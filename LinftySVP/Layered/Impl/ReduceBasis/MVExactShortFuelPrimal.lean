import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelInstall
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveSites

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage

theorem shortPrimalAt {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d r} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child)
    (past : List Query) (H : Mat m r) (side : Bool)
    (v : SlideArena.Prefix (past++[SlideHistory.record (@basicMV) H]) (slide (@basicMV) D (half d)).calls)
    (w : Window) (fit : (shortBudget₂ child D).fits w) (bill : (C5.primal (@basicMV) H).localOps.size ≤ (w.env 0).width)
    (peak : (C5.primal (@basicMV) H).peak.size ≤ (w.env 0).width) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
    let h := SlideVisitV2.ceiling s (slide (@basicMV) D (half d)).calls
    ∀ rm : SlideArena.OneRoom l past r, let g := primalFrame l past r side rm
      Top.PFrag w (SlidePrimalV2.text s.code) (SlideSingle.region g (SlideVisitV2.primalTop h g))
        (SlidePrimal.entry g H) (SlideSingle.returned g (C5.primal (@basicMV) H))
        (SlidePrimal.fee (@basicMV) H g+SlideOracleV2.extra H) := by
  intro l s h rm g
  let Q := SlideHistory.record (@basicMV) H
  have hit := shortNestedMem v
  have seen : Q ∈ (slide (@basicMV) D (half d)).calls := by
    obtain ⟨tail,eq⟩ := v
    rw [←eq]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self Q))
  obtain ⟨lo,big,kd⟩ := SlideOracleV2.half_range large
  have hr := (short_query_shape D large ad _ hit).2.1.trans kd
  have extent := (shortCursorRoom D large ad child high past side hr w fit rm).1
  have ptr : g.cp=queryBase l past r side rm := primalFrame_work l past r side rm
  change queryBase l past r side rm+96+112*(m+d+2)^2 ≤ w.hi at extent
  rw [←ptr] at extent
  have sq := Nat.le_mul_self (m+d+2)
  rw [←pow_two] at sq
  have last := primalInstallCallP w (@basicMV) s H g (by omega) (by omega) (by change r ≤ d at hr; omega)
    bill peak (shortPlacedInstall D large ad child high past H side hit w fit bill peak rm)
  apply recoverPaid (SlideVisitV2.primal (@basicMV) s H g (SlideVisitV2.visit s D ad lo big (basic_exact _) Q seen))
  intro u hu
  obtain ⟨x,i,ask,_,_,post⟩ := (shortNestedAsk rb law D large ad child high past H side v w fit) u hu
  obtain ⟨z,j,call,_,_,_⟩ := last x post
  exact ⟨z,i+(j+0),SlideLink.steps [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18] _
    (ask.seq (call.seq (Steps.skip w z)))⟩

theorem ShortMoveSite.subWords {m d i r w past dual} {D : Mat m d} {U : Change d}
    (v : ShortMoveSite w D U past i r dual) :
    let M := C5.block (applyChange D U) i r
    let t := SlideMove.subRun (@basicMV) M dual
    t.localOps.size ≤ (w.env 0).width ∧ t.peak.size ≤ (w.env 0).width := by
  intro M t
  have bill := v.bill
  have peak := v.peak
  rw [SlideMove.model] at bill peak
  exact ⟨(Nat.size_le_size ((Nat.le_add_left t.localOps _).trans (Nat.le_add_right ..))).trans bill,
    (Nat.size_le_size ((le_max_right _ t.peak).trans (le_max_left ..))).trans peak⟩

theorem ShortMoveSite.primalWords {m d i r w past side} {D : Mat m d} {U : Change d}
    (v : ShortMoveSite w D U past i r side) :
    let M := C5.block (applyChange D U) i r
    let a := C5.primal (@basicMV) (SlideVisitV2.operand M side)
    a.localOps.size ≤ (w.env 0).width ∧ a.peak.size ≤ (w.env 0).width := by
  intro M
  have h := v.subWords
  cases side with
  | false => exact h
  | true =>
    change (C5.dualMove (@basicMV) M).localOps.size ≤ _ ∧ (C5.dualMove (@basicMV) M).peak.size ≤ _ at h
    rw [SlideDualMove.model] at h
    exact ⟨(Nat.size_le_size ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))).trans h.1,
      (Nat.size_le_size ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))).trans h.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
