import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortFrame
import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortRoom

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known reg field basis)

theorem fillVolumeWidths {a : Input} {w : Window} {A : RationalBasis a.n}
    (reach : ReachableRequest a A) (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    let M := roundBlock A j
    Kern.Widths a.n (SlideGramSize.gramWidth M) (w.env 0).width ∧
      2*SlideVolume.volumeWidth M+1≤(w.env 0).width := by
  intro M
  have raw := Widths.operand_window sz (Widths.projected_kernel_std reach j 0).operands
  have wd := widths_down raw (show SlideGramSize.gramWidth M≤SlideSizeBounds.dataWidth M by
    unfold SlideSizeBounds.dataWidth; omega) (gramWidth_pos M)
  refine ⟨wd,?_⟩
  have wm : C5.width M ≤ (Widths.scale a)^462 := Widths.projected_power reach j
  have dn : a.n-j.val ≤ Widths.scale a := (Nat.sub_le ..).trans (Widths.dimension a)
  have cap : 2*SlideVolume.volumeWidth M+1 ≤ (Widths.scale a)^480 := by
    calc _ ≤ 2*(6*((Widths.scale a)^462)*(Widths.scale a)+2*((Widths.scale a)^462)+2)+1 := by
           unfold SlideVolume.volumeWidth; gcongr
         _ ≤ _ := by c5_width_bound (Widths.two a)
  exact stdBelow sz (Widths.std cap (by decide))

/-- The fixed ShortFrame field, with exactly the frozen quantifiers. -/
theorem shortFrame_proved : ShortFrame := by
  intro code a w A reach sz j large call
  obtain ⟨top,b,topFit,fits,child⟩ := call
  let fp := frameBase w a.n
  let cp := workBase fp a.n
  let M := roundBlock A j
  have hi := w.above
  have base := packetEnd w a.n
  have root := rootWords fp a.n
  have dn : a.n-j.val≤a.n := Nat.sub_le ..
  have md := Nat.mul_le_mul_left a.n dn
  have fpHigh : 257<fp := by dsimp [fp]; omega
  have space : fp+96≤cp := by dsimp [cp]; omega
  have srcEnd : projectBase fp+2*(a.n*(a.n-j.val))≤cp := by
    unfold projectBase SlideCalls.frameWords; dsimp [cp]; omega
  have dest : fp+96≤coeffBase fp a.n := by
    unfold coeffBase recordBase projectBase SlideCalls.frameWords; omega
  have destEnd : coeffBase fp a.n+(a.n-j.val)≤cp := by
    unfold coeffBase recordBase projectBase SlideCalls.frameWords; dsimp [cp]; omega
  have ad : SlideOracleV2.Admissible M := SlideOracleV2.round_suffix A reach.1.1 j
  obtain ⟨cap,hist⟩ := fillShortCapacity reach sz j large
  obtain ⟨wd,vw⟩ := fillVolumeWidths reach sz j
  have lim : Gram.limit cp a.n (a.n-j.val)≤w.hi := by
    have numeric := (rootRoom sz).2.2.2
    dsimp only [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
    have small := (rootRoom sz).2.2.1
    dsimp only [cp,fp] at *
    omega
  refine ⟨(selectCoeff M).work+fillShortExtra M,?_,Nat.add_le_add_left (fillShortExtra_le M ad large) _⟩
  exact fillShortFrameP w M fp cp (projectBase fp) (recordBase fp a.n) (coeffBase fp a.n) top b code
    large fpHigh space le_rfl srcEnd dest destEnd ad lim cap hist wd vw
    (Widths.projected_words_window reach sz j) (fun i => stdBelow sz (Widths.selected_words_std reach j i))
    topFit fits child

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
