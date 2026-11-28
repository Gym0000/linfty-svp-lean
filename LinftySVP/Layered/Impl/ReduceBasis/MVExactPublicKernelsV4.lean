import LinftySVP.Layered.Impl.ReduceBasis.MVExactTidyV4
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLParts
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Tidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds (holes)

private theorem public_frame {w t D E P Q R n k}
    (publicRun : Top.PFrag w t E P R n) (actual : Paid t D P Q k) : Top.PFrag w t D P Q n := by
  obtain ⟨b,run⟩ := actual
  intro u h
  obtain ⟨v,j,path,fund,_,_⟩ := publicRun u h
  obtain ⟨v',_,same,_,fr,out⟩ := run b.window b.fits_window u h
  obtain rfl : v=v' := uniqueMemory path same
  exact ⟨v,j,path,fund,fr,out⟩

/-- Public execution, protected physical write frame and returned numerical
words for tidy, with the same window safety premise as ckern2. -/
theorem raw_tidy_public (w : Window) {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257 < p)
    (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det) (safe : Kern2.TidySafe w p hp B U) :
    let s := C5.tidy B U
    Top.PRule w (code SlideTidy.code) (LLL.owned p m d \ holes) (copiedOperands B U p)
      [reg 216 s.localOps,reg 217 s.peak,SlideMemory.change (LLL.uBase p m d) s.out] (SlideTidy.tidyFee B U) := by
  intro s
  let rawCount := SlideTidy.arrayPaid hp B U ad.independent unit (fun _ => none)
  apply public_frame (E := LLL.owned p m d) (R := fun v => LLL.decode p m d v=C5.tidy B U) (actual := tidy_bank B U p hp ad.independent unit)
  intro u h
  exact (Kern2.tidyP w B U p hp rawCount safe) u (SlideArray.tidy hp B U u ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1)
    ((scalar_holds ..).mp h.2.2.1) (SlideWire.toPairs _ _ _ h.2.2.2.1) (fun i j =>
      SlideWire.toPairs (SlideWire.changeGrid U) _ _ h.2.2.2.2.1 j i))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
