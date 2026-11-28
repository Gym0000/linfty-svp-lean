import LinftySVP.Layered.Impl.ReduceBasis.KernDualLast
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageMath
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLPage
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 C5.Widths
open private ShortPage.transform_limit from LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLPage
open private ShortPage.fee_word from LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk
open private C5.rev_rank C5.primal_unit_all C5.return_unit_all C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic

/-- For the projected block, every input to the last five numerical rules fits
the public word width. The two ledger bounds refer to this same dual move. -/
theorem lastWidthsOfPower {a : Input} {m d X} (B : Mat m d) (rank : FullColRank B) (pos : 0<d)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^578) (wide : stdWidth a ≤ X)
    (bill : (dualMove (@exactMV) B).localOps.size ≤ X) (peak : (dualMove (@exactMV) B).peak.size ≤ X) :
    LastWidths (@exactMV) B X := by
  let x := scale a
  let q := C5.primal (@exactMV) (reverseDual B)
  let U := q.out
  let V := returnDual U
  let C := applyChange B V
  let t := C5.lll C
  let Z := combine V t.out
  let A := applyChange B Z
  let n := SlideDualMove.secondWidth C U V
  let old := arithmeticFee (SlideDualMove.firstWidth B)+q.localOps
  let pk := max (SlideDualMove.firstWidth B) q.peak
  change FinishWidths B U V C t Z old pk X
  have hx := two a
  have ur : IsUnit U.det := C5.primal_unit_all _ _
  have vr : IsUnit V.det := C5.return_unit_all _ ur
  have cr : FullColRank C := fullColRank_mul_intMatrix B rank V vr
  have ar : FullColRank A := fullColRank_mul_intMatrix B rank Z (C5.combine_unit vr (lll_unit _))
  have wideD : width (reverseDual B) ≤ x^618 := ShortPage.reverse_dual_power (e := 578) hx B rank hm hd wb
  have wideU : width (intMatrixRat U) ≤ x^678 := primalChangePower (e := 618) hx _ (C5.rev_rank B rank) pos hm hd wideD
  have wideV : width (intMatrixRat V) ≤ x^718 := returnChangePower (e := 678) hx U ur hd wideU
  have wideC : width C ≤ x^742 := product_power (i := 578) (j := 718) hx B (intMatrixRat V) hm hd hd wb wideV
  have wideT : width (intMatrixRat t.out) ≤ x^800 := (lll_output_power (k := 742) hx C cr hm hd wideC).2
  obtain ⟨wideA,wideZ,updated⟩ := tidyChangePowers (e := 578) hx B rank V vr hm hd wb
  change width A ≤ x^638 at wideA
  change width (intMatrixRat Z) ≤ x^638 at wideZ
  change width (intMatrixRat (LLL.updated A Z)) ≤ x^638 at updated
  have cost : SlideTidy.costArg B Z ≤ x^641 := C5.Widths.add (i := 640) (j := 638) hx (C5.Widths.add (i := 639) (j := 638) hx (C5.Widths.add (i := 578) (j := 638) hx wb wideA) wideZ) updated
  have cap {b e : ℕ} (h : b ≤ x^e) (small : e ≤ 1536) := (C5.Widths.std (a := a) (k := e) h small).trans wide
  have dat := data_power hx A hm hd (raise hx wideA (by decide : 638 ≤ 578+68))
  have transW : SlideLLL.transformWidth B A ≤ x^(2*(578+68)+60) :=
    ShortPage.transform_limit (e := 578) hx hm hd wb (raise hx wideA (by decide)) dat
  have pool := (kernel_of_power A ar hm hd wideA (by decide) 0).operands
  have tidy : TidyWidths B Z X := ⟨cap (dot_power hx hd (C5.Widths.add hx wb wideZ)) (by decide),
    ⟨pool.one,pool.le.trans wide,pool.bin.trans wide,pool.dot.trans wide,pool.rnd.trans wide⟩,
    cap (dot_power hx hd transW) (by decide),cap cost (by decide),
    (ShortPage.fee_word (a := a) _ (raise hx cost (by decide))).trans wide⟩
  have cnt := congrArg Run.localOps (SlideDualMove.model (@exactMV) B)
  have pkEq := congrArg Run.peak (SlideDualMove.model (@exactMV) B)
  change (dualMove (@exactMV) B).localOps=old+arithmeticFee n+t.localOps+(C5.tidy B Z).localOps at cnt
  change (dualMove (@exactMV) B).peak=max (max (max pk n) t.peak) (C5.tidy B Z).peak at pkEq
  refine ⟨⟨_,widthsOfPower (intMatrixRat U)
    (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit U ur).ne_zero) hd hd wideU (by decide) wide⟩,
    cap (dot_power hx hd (C5.Widths.add hx wb wideV)) (by decide),?_,
    cap (dot_power hx hd (C5.Widths.add hx wideV wideT)) (by decide),tidy,cnt ▸ bill,pkEq ▸ peak⟩
  exact cap (C5.Widths.add hx (C5.Widths.add hx wideC wideU) wideV) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
