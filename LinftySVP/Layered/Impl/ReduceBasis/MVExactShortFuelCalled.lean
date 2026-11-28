import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelChosen
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveFrames
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveExecution

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage

theorem shortMoveAt {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d i r past side} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (U : Change d) (v : ShortMoveSite w D U past i r side) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    ShortMoveBody w D l U past i r side := by
  intro l rm u hu
  let g := SlideArena.moveLayout l past r side rm
  let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
  let h := SlideVisitV2.ceiling s (slide (@basicMV) D (half d)).calls
  have rd := (Nat.le_add_left r i).trans v.inside
  obtain ⟨space,off⟩ := shortCursorRoom D large ad child high past side rd w fit rm
  change queryBase l past r side rm+96+112*(m+d+2)^2 ≤ w.hi at space
  change g.work ≤ queryBase l past r side rm at off
  have sq := Nat.le_mul_self (m+d+2)
  rw [←pow_two] at sq
  have dh : d<w.hi := by omega
  obtain ⟨hq,hk,_⟩ := SlideOracleV2.half_range large
  have visit := SlideVisitV2.atMove (SlideVisitV2.visit s D ad hq hk (basic_exact _)) D U side v.visit
  obtain ⟨⟨_,prepare⟩,⟨_,finish⟩⟩ := shortMoveFrames D large ad child high w fit U v rm
  have branch := moveBranchP w (@basicMV) s (hi := h) g D U i side visit (by omega) (by omega) (rd.trans_lt dh)
    v.bill v.peak (shortChosenAt rb law D large ad child high w fit U v rm)
  obtain ⟨x,i₁,ent,_,_,ready⟩ := (moveOpenP w g D U i side (by omega) (by omega) dh (rd.trans_lt dh)) u hu
  obtain ⟨y,i₂,pre,_,_,args⟩ := prepare x ready
  obtain ⟨z,i₃,call,_,_,ret⟩ := branch y args
  obtain ⟨out,i₄,tail,_,_,_⟩ := finish z ret.1
  exact ⟨out,i₁+(i₂+(i₃+i₄)),SlideLink.steps (SlideCalls.enterNested::SlideMove.allocs.map SlideFrame.Action.text) _
    (ent.seq (SlideLink.steps SlideMove.beforeTexts _ (pre.seq (SlideLink.steps (SlideVisitV2.branches s.code) _ (call.seq tail)))))⟩

/-- Window proof for the whole slide invocation on the basic provider. Both
primal moves and the post-sweep dual candidate execute at every reached tour. -/
theorem shortCalledIn {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    InstallWindow.Safety w (SlideSelectedV2.called (SlideOracleV2.basicProvider (basic_of_endpoint rb))) (Known (openingOut l D)) :=
  shortCalledIn_of_moves _ D large ad child high w fit (shortMovesAtSites D large ad child high w fit
    (fun U _ _ _ _ v => shortMoveAt rb law D large ad child high w fit U v))

/-- Joint caller with the two source-prefix checks exposed separately. -/
theorem shortFuelPhases_of_accesses {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let E := Face.bankArea ∪ Finset.Ico child (shortBudget child D).top
    let t := SlideSelectedV2.called (SlideOracleV2.basicProvider (basic_of_endpoint rb))
    (∀ w, (shortBudget₂ child D).fits w → ShortBank.Accesses w E t (Known (openingOut l D))) →
    (∀ w, (shortBudget₂ child D).fits w → ShortBank.Accesses w E (basicSuffix Mapped.basicCode)
      (WithHistory l (live l low D r) r.calls)) →
    ShortFuelPhases (basic_of_endpoint rb) D child high := by
  intro l r E t callAccess suffixAccess w fit
  obtain ⟨hi,sz,_⟩ := shortFuelTextRoom (basic_of_endpoint rb) D child w fit
  exact ⟨ShortBank.phase_of_accesses hi sz (shortCalledIn rb law D large ad child high w fit) (callAccess w fit),
    shortSuffixPhase_of_accesses rb law D large ad child high w fit (suffixAccess w fit)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
