import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallCanonicalFeesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

open private C5.completion_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open ArrayAudit (facts)

private theorem balance {m d} (a : SlidePort.Args m d) (ad : SlideOracleV2.Admissible a.basis) (fp : ℕ) :
    let t := tailBasis a
    denseFee a.coeff+((applyFee m d (width a.basis+width (intMatrixRat (installed a)))+
      (SlideShort.blockFee (shifted a) (d-1)+0))+(meterFee a fp+
      ((C5.lll t).work+SlideLLL.wrapperFee m (d-1)+(SlidePlacedInstall.embeddedPrice a+(tidyFrameFee a.basis (finalChange a)+0))))) ≤ 
      (C5.install a.basis a.coeff).work := by
  intro t
  let n := measureArg a
  let c := SlideTidy.costArg a.basis (finalChange a)
  let Z := embed (d := d) 1 (C5.lll t).out
  have u := C5.completion_unit_all a.coeff
  have rank : FullColRank (shifted a) := fullColRank_mul_intMatrix a.basis ad.independent _ u
  have block := blockFraction (shifted a) ⟨ad.positive,ad.columns_le_rows,rank⟩ (Nat.sub_le d 1)
  have bn : width (shifted a)+2 ≤ n+2 := by dsimp [n,measureArg]; omega
  have bp := block.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bn 8))
  have tp := SlideTidy.fundedFrame a.basis (finalChange a) ad
  have left : width (intMatrixRat (C5.completion a.coeff)) ≤ n := by dsimp [n,measureArg,installed]; omega
  have right : width (intMatrixRat (combine (C5.completion a.coeff) Z)) ≤ c := by change width (intMatrixRat (finalChange a)) ≤ _; dsimp only [c,SlideTidy.costArg]; omega
  have room : 3*d+6 ≤ n := by
    have p := SlideLLL.dimCharge a.basis; have t := SlideLLL.dimCharge (shifted a); have b := SlideLLL.dimCharge (intMatrixRat (installed a))
    dsimp only [n,measureArg]; omega
  have ep := (embeddedFunded (C5.completion a.coeff) Z u (left.trans (le_max_left n c)) (right.trans (le_max_right n c))
    (room.trans (le_max_left n c))).1
  change SlidePlacedInstall.embeddedPrice a ≤ 4*(max n c+2)^8 at ep
  have start := SlidePlacedInstall.startFraction a fp
  unfold SlidePlacedInstall.startUsed at start
  change _ ≤ 40*(n+2)^8 at start
  change tidyFrameFee a.basis (finalChange a) ≤ 8*(c+2)^8 at tp
  rw [work_split,SlidePlacedInstall.tidyBill]
  change denseFee a.coeff+((applyFee m d (width a.basis+width (intMatrixRat (C5.completion a.coeff)))+(_+0))+
    (meterFee a fp+((C5.lll t).work+_+(_+(_+0))))) ≤ 64*(n+2)^8+(C5.lll t).work+64*(c+2)^8
  rcases le_total n c with h|h
  · rw [max_eq_right h] at ep; omega
  · rw [max_eq_left h] at ep; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
