import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCallerFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private SlideMemory.tidyRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideTidyCaller

theorem tidyRegsPaid {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257<p) (full : FullColRank B)
    (unit : IsUnit U.det) :
    let r := C5.tidy B U
    PaidRule SlideTidy.code (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] (SlideTidy.tidyFee B U) := by
  apply (SlideBudget.paid_iff (SlideMemory.tidyRegs B U p hp) _).mpr
  apply (SlideBudget.actual_le_iff (SlideMemory.tidyRegs B U p hp) _).mpr
  intro u entry w v j st
  obtain ⟨path,bd⟩ := SlideTidy.arrayPaid hp B U full unit (fun _ => none)
  have src := SlideArray.tidy hp B U u ((scalar_holds ..).mp entry.1) ((scalar_holds ..).mp entry.2.1)
    ((scalar_holds ..).mp entry.2.2.1) (SlideWire.toPairs _ _ _ entry.2.2.2.1) (fun i k => by
      exact SlideWire.toPairs (SlideWire.changeGrid U) _ _ entry.2.2.2.2.1 k i)
  obtain ⟨_,k,go,le,_,_⟩ := path.run path.budget.window u path.budget.fits_window src
  exact (SlideFuel.count_unique st go).le.trans (le.trans bd)

def tidyFrameFee {m d} (B : Mat m d) (U : Change d) :=
  38+(3+(SlideFrameCopy.copyFee (2*(m*d))+(SlideFrameCopy.copyFee (2*(d*d))+
    (9+(SlideTidy.tidyFee B U+(15+(SlideFrameCopy.copyFee (2*(d*d))+0)))))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· slide_lll_reads); (· intro i h; slide_lll_bounds)))
theorem tidyFramePaid {m d} (B : Mat m d) (U : Change d) (full : FullColRank B) (unit : IsUnit U.det) (fp p bp up dst ms ds bs us os old pk : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p)
    (b : Buffer fp p bp (2*(m*d))) (u : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d)))
    (hm : ms<42) (hd : ds<42) (hd₀ : ds≠12) (hd₁ : ds≠13)
    (hb : bs<42) (hu : us<42) (ho : os<42) (ho₀ : os≠12) (ho₁ : os≠13) :
    let r := C5.tidy B U
    PaidRule (SlideMatrices.tidy ms ds bs us os) (lllArea fp p m d dst)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs bp,field fp us up,field fp os dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis bp B,change up U]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] (tidyFrameFee B U) := by
  intro r
  have bh := b.high
  have uh := u.high
  have dh := out.high
  have be := b.ending
  have ue := u.ending
  have de := out.ending
  have bf := b.separated
  have uf := u.separated
  have df := out.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at df
  let c := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=c at rEnd
  change c+2*(d*d) ≤ LLL.limit p m d at uEnd
  apply startPaid
  stp advancePaid (SlideStraightCost.paid (applyLayout fp ms ds 11 m d p hf) (ok := rfl))
  stp advancePaid (SlideStraightCost.paid (store fp 42 c 194 (by decide)) (ok := rfl))
  stp advancePaid (paidCopyPlane B fp ms ds bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  stp advancePaid (paidCopyPlane (SlideWire.changeGrid U) fp ds ds us 42 up c hf uh (by omega)
    (by omega) (by omega) (by decide) (Or.inr (by omega)))
  stp advancePaid (SlideStraightCost.paid (basicRegs fp ms ds 11 m d p hf) (ok := rfl))
  stp advancePaid (tidyRegsPaid B U p (by omega) full unit)
  stp advancePaid (SlideStraightCost.paid (ledgerRule fp old pk r.localOps r.peak hf) (ok := rfl))
  stp advancePaid (paidCopyPlane (SlideWire.changeGrid r.out) fp ds ds 42 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_lll_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
