import LinftySVP.Layered.Impl.ReduceBasis.Kern3Bounds
import LinftySVP.Layered.Impl.ReduceBasis.Kern3ShortPage
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVisitWidths
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishContext

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths

theorem lllAtPage {m d e p fp} {a : Input} (w : Window) (fit : (Placements.pageBudget a fp 0).fits w)
    (B : Mat m d) (rank : FullColRank B) (pos : 0<d) (mh : m≤a.n) (dh : d≤a.n)
    (basis : width B ≤ (scale a)^e) (degree : 2*(e+68)+70 ≤ 1536)
    (hp : 257<p) (room : Kern3.addressTop p m d ≤ w.hi) : InstallWindow.TailRegs w p B := by
  have endAt : fp+page a.n a.S ≤ w.hi := fit.1
  have fuel := Kern3.fuel_in_page B rank (dh.trans (dimension a)) (raise (two a) basis (by omega : e≤665))
  have hm := mh.trans (dimension a)
  have hd := dh.trans (dimension a)
  have wide := std_in_page fit
  apply Kern3.lllRegsP_of_widths w B p hp (SlideLLL.numerical hp B rank) pos
    (Kern3.startWidths_of_power B rank hm hd basis (by omega) (max_le room (by omega)) (Kern.window_bits w) wide)
  intro n A U ops pk visit
  exact ⟨(Kern3.visitBounds_of_power B rank hm hd basis degree wide n A U ops pk visit).1,_,_,
    visit_widths visit rank hm hd basis degree w fit⟩

private theorem tidyTransform {m d x e b y sw : ℕ} (hx : 2≤x) (hm : m ≤ x) (hd : d ≤ x)
    (wb : b ≤ x^e) (wy : y ≤ x^e) (ws : sw ≤ x^(2*e+44)) :
    6*(SlideGramSize.inverseWidth d (b+b+m)+b+d+y+m)+3+sw ≤ x^(2*e+60) := by
  unfold SlideGramSize.inverseWidth
  c5_matrix_bound hx

/-- Size-pass, both integer products, and every successive square in the tidy fee. -/
theorem tidyWidthsAtPage {m d e fp} {a : Input} (w : Window) (fit : (Placements.pageBudget a fp 0).fits w)
    (B : Mat m d) (U : Change d) (full : FullColRank (applyChange B U)) (hm : m ≤ scale a) (hd : d ≤ scale a)
    (wb : width B ≤ (scale a)^e) (wu : width (intMatrixRat U) ≤ (scale a)^e)
    (wy : width (applyChange B U) ≤ (scale a)^e)
    (wv : width (intMatrixRat (LLL.updated (applyChange B U) U)) ≤ (scale a)^e)
    (degree : 2*e+70 ≤ 1536) : KernDual.TidyWidths B U (w.env 0).width := by
  let x := scale a
  let Y := applyChange B U
  have hx : 2 ≤ x := two a
  have wide := std_in_page fit
  have c := kernel_of_power Y full hm hd wy (by omega) 0
  have tw : SlideLLL.transformWidth B Y ≤ x^(2*e+60) :=
    tidyTransform hx hm hd wb wy (data_power hx Y hm hd wy)
  have sum : SlideTidy.costArg B U ≤ x^(e+3) :=
    (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx wb wy) wu) wv).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have fee := InstallWindow.arithmeticFee_bits (SlideTidy.costArg B U)
  refine ⟨((C5.Widths.std (dot_power hx hd (C5.Widths.add hx wb wu)) (by omega)).trans wide),
    Kern3.relaxWidths c.operands wide,((C5.Widths.std (dot_power hx hd tw) (by omega)).trans wide),
    (C5.Widths.std sum (by omega)).trans wide,?_⟩
  apply fee.trans
  apply (C5.Widths.std (k := e+15) _ (by omega)).trans wide
  calc
    _ ≤ 7+8*(x^(e+3)+2) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
