import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveData
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageMath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths
open private C5.rev_rank C5.primal_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

def shortDualPeak {m r} (o : Oracle) (M : Mat m r) :=
  let H := reverseDual M
  let U := (C5.primal o H).out
  let V := returnDual U
  let C := applyChange M V
  let t := lll C
  let Z := combine V t.out
  let A := applyChange M Z
  max (width M) (max (width H) (max (width (intMatrixRat U)) (max (width (intMatrixRat V))
    (max (width C) (max (width (intMatrixRat t.out)) (max (width (intMatrixRat Z))
    (max (width A) (width (intMatrixRat (LLL.updated A Z))))))))))

theorem shortDualData {m d i r w past} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (U : Change d) (v : ShortMoveSite w D U past i r true) :
    let M := C5.block (applyChange D U) i r
    shortDualPeak (@basicMV) M ≤ (m+d+2)^126*(width D+2) := by
  intro M
  let H := reverseDual M
  let Q := (C5.primal (@basicMV) H).out
  let V := returnDual Q
  let C := applyChange M V
  let x := m+d+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have rd := (Nat.le_add_left r i).trans v.inside
  have hr : r ≤ x := by dsimp [x]; omega
  have pos : 0<r := by have := v.two; omega
  have rank := block_rank _ (fullColRank_mul_intMatrix D ad.independent U v.state.1) i r v.inside
  obtain ⟨base,rev⟩ := shortBlockWidths D large ad U v.state v.inside
  have uq := C5.primal_unit_all (@basicMV) H
  apply linearize (k := 125) hx
  intro e wd
  have wb : width M ≤ x^(e+16) := shortWidthPower (k := 13) hx wd base
  have wh : width H ≤ x^(e+20) := shortWidthPower (k := 17) hx wd rev
  have wq : width (intMatrixRat Q) ≤ x^(e+80) :=
    shortSubPower (@basicMV) H (C5.rev_rank _ rank) pos (basic_exact _) hx hm hr wh false
  have wv := KernDual.returnChangePower hx Q uq hr wq
  have wc := Kern3.dualBasis_power hx (@basicMV) M rank pos (basic_exact _) hm hr wh
  have wt := (lll_output_power hx C (Kern3.dualBasis_rank (@basicMV) M rank) hm hr wc).2
  obtain ⟨wa,wz,wp⟩ := KernDual.tidyChangePowers hx M rank V (C5.return_unit_all _ uq) hm hr wb
  simp only [shortDualPeak,max_le_iff]
  exact ⟨raise hx wb (by omega),raise hx wh (by omega),raise hx wq (by omega),raise hx wv (by omega),
    raise hx wc (by omega),raise hx wt (by omega),raise hx wz (by omega),raise hx wa (by omega),raise hx wp (by omega)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
