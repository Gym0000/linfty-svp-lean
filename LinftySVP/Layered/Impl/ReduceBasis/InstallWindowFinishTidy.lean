import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishContext
import LinftySVP.Layered.Impl.ReduceBasis.Kern2TidyRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop

/-! Public-window tidy with the actual array fee and the complete
transposed return plane. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (reg basis change)
open SlideInstall
open private SlideMemory.tidyRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideTidyCaller
open private C5.completion_unit_all C5.combine_unit C5.embed_unit from LinftySVP.Layered.Proofs.C5.Slide

theorem tidyRegsP (w : Window) {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257 < p)
    (full : FullColRank B) (unit : IsUnit U.det) (safe : Kern2.TidySafe w p hp B U) :
    Top.PRule w SlideTidy.code (LLL.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 (C5.tidy B U).localOps,reg 217 (C5.tidy B U).peak,change (LLL.uBase p m d) (C5.tidy B U).out]
      (SlideTidy.tidyFee B U) := by
  have inner := Kern2.tidyP w B U p hp (SlideTidy.arrayPaid hp B U full unit (fun _ => none)) safe
  apply Top.fillResultP (Q := fun v => LLL.decode p m d v=C5.tidy B U) (D := LLL.owned p m d) _
    (SlideMemory.PhysicalRule.uniform (SlideMemory.tidyRegs B U p hp))
  intro u h
  exact inner u (SlideArray.tidy hp B U u ((SlideMemory.scalar_holds ..).mp h.1)
    ((SlideMemory.scalar_holds ..).mp h.2.1) ((SlideMemory.scalar_holds ..).mp h.2.2.1)
    (SlideWire.toPairs _ _ _ h.2.2.2.1) (fun i j => SlideWire.toPairs _ _ _ h.2.2.2.2.1 j i))

private theorem transform_scalar {m d x b t s : ℕ} (hx : 2 ≤ x) (hm : m ≤ x) (hd : d ≤ x)
    (wb : b ≤ x^462) (wt : t ≤ x^714) (ws : s ≤ x^(2*714+44)) :
    6*(SlideGramSize.inverseWidth d (b+b+m)+b+d+t+m)+3+s ≤ x^1490 := by
  unfold SlideGramSize.inverseWidth
  c5_matrix_bound hx

theorem tidy_unit {m d} (args : SlidePort.Args m d) (pos : 0 < d) : IsUnit (finalChange args).det :=
  C5.combine_unit (C5.completion_unit_all args.coeff)
    (C5.embed_unit 1 (by omega) _ (C5.lll_unit (tailBasis args)))

theorem tidySafe_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (w : Window) (p : ℕ) (hp : 257 < p)
    (lim : LLL.limit p a.n (a.n-j.val) ≤ w.hi) (mh : a.n ≤ w.hi) (fit : stdWidth a ≤ (w.env 0).width) :
    Kern2.TidySafe w p hp (roundArgs A j).basis (finalChange (roundArgs A j)) := by
  let args := roundArgs A j
  let B := args.basis
  let U := finalChange args
  let Y := applyChange B U
  let V := LLL.updated Y U
  let d := a.n-j.val
  have hd : 0 < d := by dsimp [d]; omega
  have hx := Widths.two a
  have hm := Widths.dimension a
  have ds := (Nat.sub_le a.n j.val).trans hm
  have full : FullColRank B := Widths.projected_rank reach j
  have yf : FullColRank Y := Widths.tidy_rank B full hd
  have ws := Widths.install_matrices reach j
  have b : width B ≤ (Widths.scale a)^462 := Widths.projected_power reach j
  have u : width (intMatrixRat U) ≤ (Widths.scale a)^690 := ws.change
  have y : width Y ≤ (Widths.scale a)^714 := ws.tidy
  have outEq : (C5.install B args.coeff).out=V :=
    (congrArg Run.out (install_model args)).trans (congrArg Run.out (SlideTidy.model B U))
  have v : width (intMatrixRat V) ≤ stdWidth a := outEq ▸ (Widths.install_width_std reach j).1
  let W := (Widths.scale a)^690
  have wB : width B ≤ W := Widths.raise hx b (by decide)
  have wW : W ≤ (w.env 0).width := (Widths.std (le_refl W) (by decide)).trans fit
  have dot := (Widths.std (Widths.dot_power hx ds (le_refl W)) (by decide)).trans fit
  have wd := (Widths.install_kernels_std reach j).2.2.operands
  have wd' : Kern.Widths a.n (SlideSizeBounds.dataWidth Y) (w.env 0).width :=
    ⟨wd.one,wd.le.trans fit,wd.bin.trans fit,wd.dot.trans fit,wd.rnd.trans fit⟩
  have tw : SlideLLL.transformWidth B Y ≤ (Widths.scale a)^1490 :=
    transform_scalar hx hm ds b y (Widths.data_power hx Y hm ds y)
  have factors := SlideLLL.transformWidths B Y U full rfl yf
  have ledger := finish_ledger reach j
  let R := C5.tidy B U
  have cost : (SlideTidy.costArg B U).size ≤ (w.env 0).width := by
    have pk : R.peak=SlideTidy.costArg B U := congrArg Run.peak (SlideTidy.model B U)
    rw [←pk]
    exact (Nat.size_le_size (le_max_right _ R.peak)).trans (ledger.2.trans fit)
  have fee : (arithmeticFee (SlideTidy.costArg B U)).size ≤ (w.env 0).width := by
    have op : R.localOps=arithmeticFee (SlideTidy.costArg B U) := congrArg Run.localOps (SlideTidy.model B U)
    rw [←op]
    exact (Nat.size_le_size (Nat.le_add_left R.localOps _)).trans (ledger.1.trans fit)
  exact Kern2.tidySafe w hp B U hd lim (by change 2 ≤ w.width+(max w.hi 0).size+2; omega) mh
    (Widths.entry_of_width B (wB.trans wW)) (Widths.entry_of_width Y ((Widths.std y (by decide)).trans fit))
    (Widths.entry_of_width _ (u.trans wW)) (Widths.entry_of_width _ (v.trans fit))
    (Widths.entry_of_width B wB) (Widths.entry_of_width _ u) dot wd' (SlideSizeBounds.sizeOperands Y yf 0)
    factors.1 factors.2 ((Widths.std (Widths.dot_power hx ds tw) (by decide)).trans fit) cost fee

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
