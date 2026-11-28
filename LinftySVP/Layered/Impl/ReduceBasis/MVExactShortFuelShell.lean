import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelFront
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelQueryBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReserve
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFinish
import LinftySVP.Layered.Impl.ReduceBasis.Kern4LLL

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory Mapped FasterSVP.GDD26

theorem shortLLLIn_of_widths₂ {m d W} (w : Window) (B : Mat m d) (p : ℕ) (hp : 257<p)
    (rank : FullColRank B) (start : Kern4.StartWidths₂ w.hi (w.env 0).width p m d W B)
    (visits : Kern4.VisitBounds₂ (w.env 0).width B) : ShortLLLIn w p B :=
  (InstallWindow.ofPFrag (Kern4.lllRegsP_any₂ w B p hp (SlideLLL.numerical hp B rank) start visits)).safety

/-- The caller's allowance for the whole basic query includes the two copies,
the mapped ledger, all width meters, and transport of the selected coefficients. -/
theorem shortBasicShellAt {m d i j} (D : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible D) (H : Mat i j)
    (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls)
    (child p : ℕ) (high : 257<p) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (space : p+64*2^j*(i+j+2)^2 ≤ w.hi) :
    let q := BasicPreparation.scratch p i j
    let fp := frame p i j
    let up := LLL.uBase q i j
    let s := lll H
    let limit := preparedPointerLimit fp (applyChange H s.out)
    (∀ u, UniformMappedTail.Input H s fp up 0 0 limit u → ∃ v k, Steps w UniformMappedTail.code u v k) ∧
      (ShortLLLIn w q H → BasicShell w p H) := by
  intro q fp up s limit
  obtain ⟨packet,winner,dim⟩ := shortBasicVisitRoom H p
  have packet := packet.trans_le space
  have room := basicRoom p i j high
  obtain ⟨operand,bill,prep⟩ := shortBasicVisitWords D large ad H hit
  have wordRoom : shortWords m d (C5.width D)+_+2 ≤ _ := fit.2
  change Mapped.widthArg H s.out+j+2 ≤ _ at operand
  have operands : Mapped.widthArg H s.out+j+2 ≤ (w.env 0).width := by omega
  have count : ∀ n ≤ (basicMV H).work, n.size ≤ (w.env 0).width := fun n h =>
    (Nat.size_le_size h).trans (bill.trans (by omega))
  let C := applyChange H s.out
  have acc : SlideOracleV2.Admissible H := (short_query_shape D large ad _ hit).2.2
  have nz := (prepared_shortest C (fullColRank_mul_intMatrix H acc.independent s.out (lll_unit H)) acc.positive).2.1
  have bd : GlueTailBounds w H s fp up limit := ⟨room.uHigh,room.changeEnd,
    lt_of_le_of_lt (Nat.le_add_right ..) packet,(winner.trans space),by omega,?_,operands,count,Top.FillPeak.basicGood H⟩
  case refine_1 =>
    intro zero
    apply nz
    rw [zero]
    exact Matrix.mulVec_zero C
  have finish : ∀ u, UniformMappedTail.Input H s fp up 0 0 limit u →
      ∃ v k, Steps w UniformMappedTail.code u v k := by
    intro u pre
    obtain ⟨sp,hsp,atPtr⟩ := pre.2
    obtain ⟨v,k,meters,ready,ptr⟩ := glueTailMeters w H s fp up 0 0 limit sp bd hsp u ⟨pre.1,atPtr⟩
    obtain ⟨z,h,tail⟩ := glueTransport w H s fp up 0 0 limit sp bd hsp ready ptr
    exact ⟨z,_,SlideLink.steps [joinCost,measure] _ (meters.seq (tail.seq (Steps.skip w z)))⟩
  refine ⟨finish,fun core => ⟨?_,finish⟩⟩
  intro u pre
  change width H+width C+width (intMatrixRat s.out)+zwidth (svpPrepared C).out+j+2 ≤ _ at operands
  obtain ⟨v,k,st,_⟩ := shortBasicFront H p high w packet (dim.trans_le space) (by omega) (by change width C ≤ _; omega)
    (count _ prep) core u pre
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
