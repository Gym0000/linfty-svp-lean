import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelDualLast
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelPrimal
import LinftySVP.Layered.Impl.ReduceBasis.KernDualOpening
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageDualPrimalCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open private SlideVisitV2.childRunV2 from LinftySVP.Layered.Impl.ReduceBasis.SlideMoveBranchV2
open private Kern4.fee_bits from LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy
open private addressBounds from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRequiredTops
open private extraTwo from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSites

theorem shortChosenAt {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d i r past side} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget₂ child D).fits w) (U : Change d) (v : ShortMoveSite w D U past i r side) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
    let h := SlideVisitV2.ceiling s (slide (@basicMV) D (half d)).calls
    let M := C5.block (applyChange D U) i r
    ∀ rm : SlideArena.OneRoom l past r, let g := SlideArena.moveLayout l past r side rm
      Top.PFrag w (SlideVisitV2.chosenCode s.code side) (SlideSingle.region g.child (SlideVisitV2.chosenTop h g side))
        (SlidePrimal.entry g.child M) (SlideSingle.returned g.child (SlideMove.subRun (@basicMV) M side))
        (SlideVisitV2.chosenFee (@basicMV) g M side) := by
  intro l s h M rm g
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have vis := SlideVisitV2.atMove (SlideVisitV2.visit s D ad hq hk (basic_exact _)) D U side v.visit
  have record := v.visit
  rw [SlideHistory.moveAt_calls] at record
  obtain ⟨bill,peak⟩ := v.primalWords
  have pr := shortPrimalAt rb law D large ad child high past (SlideVisitV2.operand M side) side record w fit bill peak rm
  apply recoverPaid (SlideVisitV2.childRunV2 (@basicMV) s (hi := h) g M side vis)
  cases side with
  | false => exact (InstallWindow.ofPFrag pr).safety
  | true =>
    let a := g.child
    let p := SlideDualMove.work a
    let S := (m+d+2)^126*(width D+2)
    have rank : FullColRank M := block_rank _ (fullColRank_mul_intMatrix D ad.independent U v.state.1) i r v.inside
    have rd := (Nat.le_add_left r i).trans v.inside
    have pos : 0<r := by have := v.two; omega
    have rmrow := rd.trans ad.columns_le_rows
    have dim : m+r+2 ≤ m+d+2 := by omega
    have square : r+r+2 ≤ m+d+2 := by omega
    have data := shortDualData D large ad U v
    have ws : ShortWordRoom m r S (w.env 0).width := shortWordRoom D large ad child w fit dim (by decide : 126+17 ≤ 256)
    have sq : ShortWordRoom r r S (w.env 0).width := shortWordRoom D large ad child w fit square (by decide : 126+17 ≤ 256)
    have field : shortDualPeak (@basicMV) M ≤ S := data
    simp only [shortDualPeak,max_le_iff] at field
    obtain ⟨bw,hw,_,_,cw,_⟩ := field
    let C := Kern3.dualBasis (@basicMV) M
    have ww := ws.fee
    have amount : SlideDualMove.firstWidth M ≤ 5*S := by change width M+width (reverseDual M) ≤ _; omega
    have wideD := Kern4.dualWidths₂ M rank ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (show width M ≤ 4*S by omega) 2)).trans ws.tidy)
    have off : p ≤ queryBase l past r true rm := Nat.le_add_right p 96
    have cap := (shortCursorRoom D large ad child high past true rd w fit rm).1
    change queryBase l past r true rm+96+112*(m+d+2)^2 ≤ w.hi at cap
    have free : p+100*(m+d+2)^2 ≤ w.hi := by omega
    have sqr := Nat.le_mul_self (m+d+2)
    rw [←pow_two] at sqr
    have mh : m<w.hi := by omega
    have rh := rmrow.trans_lt mh
    have hrN := rd.trans (Nat.le_add_left d m)
    obtain ⟨lim,limD,_,_⟩ := shortWorkspaceLimits free (Nat.le_add_right m d) hrN hrN
    have hit : SlideHistory.record (@basicMV) (reverseDual M) ∈ _ := shortNestedMem record
    have hr := (short_query_shape D large ad _ hit).2.1
    have room := (short_basic_room D child high ad hr past true rm).trans (shortBudget₂_covers child D).1
    have roof : Kern3.requiredTop p C ≤ (shortBudget₂ child D).top := max_le
      (((addressBounds _ m r pos).2.2 p off).trans room)
      ((short_dual_fuel D large ad M rank hit).trans (Nat.le_add_left ..))
    have lll := shortLLLAt D C (Kern3.dualBasis_rank (@basicMV) M rank) p (by dsimp only [p]; dual_layout a)
      child w fit dim (extraTwo (by (have := ad.columns_le_rows; omega)) (by omega : 0<width D+2) cw) (by decide) roof
    have visits := v.subWords
    have first := KernDual.openP w a M (by change p ≤ _; omega) mh.le rh.le
    have before := KernDual.beforePackedP w a M rank lim mh rh wideD (amount.trans (by omega))
      ((Kern4.fee_bits _).trans (by omega))
    have mid := dualPrimalCallP w (@basicMV) s (hi := h) M a (by change p+96 < _; omega) mh rh visits.1 visits.2 pr
    have last := shortDualLast w (@basicMV) M a (SlideOracleV2.admissible_of_rank M pos rank)
      (max_lt lim limD) mh data ws sq visits.1 visits.2 lll
    intro u hu
    obtain ⟨x,i,opened,_,_,ready⟩ := first u hu
    obtain ⟨y,j,prepared,_,_,args⟩ := before x ready
    obtain ⟨z,k,called,_,_,out⟩ := mid y args
    obtain ⟨ret,t,finished,_,_,_⟩ := last z out
    exact ⟨ret,i+(j+(k+t)),SlideLink.steps (SlideCalls.enterNested::SlideDualMove.allocs.map SlideFrame.Action.text) _
      (opened.seq (SlideLink.steps SlideDualMove.beforeTexts _ (prepared.seq (called.seq finished))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
