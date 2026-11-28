import LinftySVP.Layered.Impl.ReduceBasis.KernDualFrame
import LinftySVP.Layered.Impl.ReduceBasis.Kern2TidyRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

/-- The three numerical input bounds for the two products and the size pass,
together with the measured total and the repeated-square fee. -/
structure TidyWidths {m d} (B : Mat m d) (U : Change d) (X : ℕ) : Prop where
  applyDot : 1+d*(2*(width B+width (intMatrixRat U))+1) ≤ X
  sizePass : Kern.Widths m (SlideSizeBounds.dataWidth (applyChange B U)) X
  transformDot : 1+d*(2*SlideLLL.transformWidth B (applyChange B U)+1) ≤ X
  total : SlideTidy.costArg B U ≤ X
  fee : (arithmeticFee (SlideTidy.costArg B U)).size ≤ X

private theorem tidyRegsP (w : Window) {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257<p)
    (rank : FullColRank B) (unit : IsUnit U.det) (hd : 0<d) (lim : LLL.limit p m d ≤ w.hi) (mh : m ≤ w.hi)
    (D : TidyWidths B U (w.env 0).width) :
    let r := C5.tidy B U
    Top.PRule w SlideTidy.code (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] (SlideTidy.tidyFee B U) := by
  intro r
  let A := applyChange B U
  have full : FullColRank A := fullColRank_mul_intMatrix B rank U unit
  have transform := SlideLLL.transformWidths B A U rank rfl full
  have cap := D.total
  dsimp only [SlideTidy.costArg] at cap
  have ws := D.sizePass
  have safe := Kern2.tidySafe w hp B U hd lim (by (have := ws.bin; have := ws.one; omega)) mh
    (fun i j => SlideArrayCost.widthAt B i j (by omega))
    (fun i j => SlideArrayCost.widthAt A i j (by dsimp only [A]; omega))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat U) i j (by omega))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat (LLL.updated A U)) i j (by dsimp only [A]; omega))
    (fun i j => SlideArrayCost.widthAt B i j (Nat.le_add_right ..))
    (fun i j => SlideArrayCost.widthAt (intMatrixRat U) i j (Nat.le_add_left ..)) D.applyDot
    ws (SlideSizeBounds.sizeOperands A full 0) transform.1 transform.2 D.transformDot
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans D.total) D.fee
  have dense := Kern2.tidyP w B U p hp (SlideTidy.arrayPaid hp B U rank unit (fun _ => none)) safe
  apply Kern2.paidP (tidyRegsPaid B U p hp rank unit)
  intro u entry
  have src := SlideArray.tidy hp B U u ((scalar_holds ..).mp entry.1) ((scalar_holds ..).mp entry.2.1)
    ((scalar_holds ..).mp entry.2.2.1) (SlideWire.toPairs _ _ _ entry.2.2.2.1)
    (fun i k => SlideWire.toPairs (SlideWire.changeGrid U) _ _ entry.2.2.2.2.1 k i)
  obtain ⟨v,k,st,_⟩ := dense u src
  exact ⟨v,k,st⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_lll_reads); (· intro i hi; slide_lll_bounds)))
theorem tidyP (w : Window) {m d} (B : Mat m d) (U : Change d) (fp p bp up dst old pk : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (b : Buffer fp p bp (2*(m*d))) (u : Buffer fp p up (2*(d*d)))
    (out : Buffer fp p dst (2*(d*d))) (rank : FullColRank B) (unit : IsUnit U.det)
    (hd : 0<d) (lim : LLL.limit p m d < w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (D : TidyWidths B U (w.env 0).width) (bill : (old+(C5.tidy B U).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (C5.tidy B U).peak).size ≤ (w.env 0).width) :
    let r := C5.tidy B U
    Top.PRule w (SlideMatrices.tidy 0 1 2 23 10) (lllArea fp p m d dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 23 up,field fp 10 dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis bp B,change up U]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] (tidyFrameFee B U) := by
  intro r
  apply reprice (tidyFramePaid B U rank unit fp p bp up dst 0 1 2 23 10 old pk hf fe b u out
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨⟨bh,bf⟩,be⟩ := b
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨oh,ofr⟩,oe⟩ := out
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at ofr
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  let c := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=c at rEnd
  change c+2*(d*d) ≤ LLL.limit p m d at uEnd
  have cap := D.total
  dsimp only [SlideTidy.costArg] at cap
  have final : r.out=LLL.updated (applyChange B U) U := by dsimp only [r]; rw [SlideTidy.model]; rfl
  apply Top.beginP
  adv (Kern.applyLayoutP w fp m d p hf (by omega) (by omega) lim.le)
  adv (Top.storeP w fp 42 c 194 (by decide) hf (by omega) (by omega))
  adv (copyP w B fp 0 1 2 11 bp p hf bh (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr be) mh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => SlideArrayCost.widthAt B i j (by omega)))
  adv (copyP w (SlideWire.changeGrid U) fp 1 1 23 42 up c hf uh (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by omega)) dh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => SlideArrayCost.widthAt (intMatrixRat U) j i (by omega)))
  adv (Kern.basicRegsP w fp m d p hf (by omega) mh dh (by omega))
  adv (tidyRegsP w B U p (by omega) rank unit hd lim.le mh.le D)
  adv (ShortPage.collectP w fp old pk r.localOps r.peak hf (by omega) bill peak)
  adv (copyP w (SlideWire.changeGrid r.out) fp 1 1 42 10 c dst hf (by omega) oh (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)) dh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => SlideArrayCost.widthAt (intMatrixRat r.out) j i (by rw [final]; omega)))
  exact Top.finishP (by slide_lll_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
