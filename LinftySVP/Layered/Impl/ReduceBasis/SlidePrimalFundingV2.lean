import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallProductFunding

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInstall Preprocessing FasterSVP.GDD26

open private C5.completion_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

theorem startFraction {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    startUsed a fp ≤ 40*(measureArg a+2)^8 := by
  let n := measureArg a
  let t := n+2
  let X := width a.basis
  let Y := zwidth a.coeff
  let w := width a.basis+width (intMatrixRat (C5.completion a.coeff))
  have hw : w ≤ n := by dsimp [w,n,measureArg,installed]; omega
  have xb : X ≤ n := by dsimp [X,n,measureArg]; omega
  have yb : Y ≤ n := by dsimp [Y,n,measureArg]; omega
  have dm : d ≤ n := by dsimp [X,C5.width] at xb; omega
  have rm : m ≤ n := by dsimp [X,C5.width] at xb; omega
  have e := Completion.magnitude_size a.coeff
  have cap : Completion.stepBound d (Completion.magnitude a.coeff).size ≤ 30+7*(n*n)+7*n+(39+30*n+17*n)*n := by
    unfold Completion.stepBound
    gcongr <;> first | exact dm | exact (e.trans yb) | omega
  have ask := SlideAsk.overhead_le a.basis a.coeff n (by dsimp [n,measureArg]; omega)
  have meter := meterFee_le a fp
  have product := SlideShort.applyFee_polynomial rm dm hw
  have wrap : SlideLLL.wrapperFee m (d-1) ≤ 77+20*(n*n)+20*(n*n) := by
    rw [SlideLLL.wrapper_eq]; gcongr <;> omega
  have tr : SlideTransfer.frameFee true d d ≤ 12+(5+(5+(13+6)*n+6)*n) := by
    simp only [SlideTransfer.frameFee,SlideTransfer.tableFee,SlideTransfer.cellFee,ite_true]; gcongr
  have advance : SlideOracleV2.extra a.basis ≤ 32*t^8 := by
    rw [SlideOracleV2.extra_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [t,X] at *; omega) 8)
  change SlideAsk.overhead a.basis a.coeff ≤ 300*t^3 at ask
  change meterFee a fp ≤ 33+500*t^3 at meter
  change applyFee m d w ≤ 500*t^4 at product
  have pos : 5 ≤ n := by
    have x := SlideLLL.dimCharge a.basis; dsimp only [n,measureArg]; have := SlideLLL.dimCharge (shifted a); omega
  have math (n : ℕ) (hn : 5 ≤ n) :
      300*(n+2)^3+168+(204+(30+7*(n*n)+7*n+(39+30*n+17*n)*n)+(12+(5+(5+(13+6)*n+6)*n))+
      (33+500*(n+2)^3))+(77+20*(n*n)+20*(n*n))+500*(n+2)^4 ≤ 8*(n+2)^8 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn; ring_nf; omega
  have control := math n pos
  change _ ≤ 40*t^8
  unfold startUsed denseFee prefixFee
  rw [show setupFee=204 from by decide]
  dsimp only [w] at product
  dsimp only [t] at ask meter product advance ⊢
  omega

theorem blockPaidActual {m d} (l : Layout m d) (a : SlidePort.Args m d) (ad : FullColRank (shifted a)) :
    SlideBudget.actual (blockPath l a) ≤ SlideShort.blockFee (shifted a) (d-1) := by
  apply (SlideBudget.paid_iff (blockPath l a) _).mp
  exact SlideShort.blockPaid (SlideInstall.shifted a) l.fp l.work _ _ 21 41 18 22 1 (d-1) l.high (by placed_install_bounds l)
    (by placed_buffer l) (by placed_buffer l) (by decide) (by decide) (by decide) (by decide) ad

theorem tidyPaidActual {m d} (l : Layout m d) (a : SlidePort.Args m d) (full : FullColRank a.basis)
    (unit : IsUnit (finalChange a).det) :
    SlideBudget.actual (tidyPath l a) ≤ tidyFrameFee a.basis (finalChange a) := by
  apply (SlideBudget.paid_iff (tidyPath l a) _).mp
  exact tidyFramePaid a.basis (finalChange a) full unit l.fp l.work l.bp _ l.dst 0 1 2 24 10 _ _ l.high (by placed_install_bounds l)
    ⟨⟨l.basisHigh,Or.inl l.basisEnd⟩,by placed_install_bounds l⟩ (by placed_buffer l)
    ⟨⟨l.outHigh,Or.inl l.outEnd⟩,by placed_install_bounds l⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem tidyBill {m d} (B : Mat m d) (U : Change d) : (C5.tidy B U).work=arithmeticFee (SlideTidy.costArg B U) := by
  rw [SlideTidy.model]; simp [C5.arithmetic,C5.paid,Run.work]

theorem innerBalance {m d} (a : SlidePort.Args m d) (l : Layout m d) (ad : SlideOracleV2.Admissible a.basis) :
    SlideBudget.actual (blockPath l a)+embeddedPrice a+SlideBudget.actual (tidyPath l a) ≤ 
      (debit a.basis a.coeff-startUsed a l.fp)+(C5.tidy a.basis (finalChange a)).work := by
  let n := measureArg a
  let c := SlideTidy.costArg a.basis (finalChange a)
  let Z := embed (d := d) 1 (C5.lll (tailBasis a)).out
  have u := C5.completion_unit_all a.coeff
  have rank : FullColRank (shifted a) := fullColRank_mul_intMatrix a.basis ad.independent _ u
  have q := ad.positive
  have v : IsUnit (finalChange a).det := C5.combine_unit u (C5.embed_unit 1 (by omega : 1+(d-1) ≤ d) _ (C5.lll_unit _))
  have ba := (blockPaidActual l a rank).trans (blockFraction _ ⟨ad.positive,ad.columns_le_rows,rank⟩ (Nat.sub_le ..))
  have bn : C5.width (shifted a)+2 ≤ n+2 := by dsimp [n,measureArg]; omega
  have bp := ba.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bn 8))
  have tp := (tidyPaidActual l a ad.independent v).trans (SlideTidy.fundedFrame a.basis (finalChange a) ad)
  have left : C5.width (intMatrixRat (C5.completion a.coeff)) ≤ n := by dsimp [n,measureArg,installed]; omega
  have out : C5.width (intMatrixRat (combine (C5.completion a.coeff) Z)) ≤ c := by
    change C5.width (intMatrixRat (finalChange a)) ≤ c; dsimp only [c,SlideTidy.costArg]; omega
  have room : 3*d+6 ≤ n := by
    have p := SlideLLL.dimCharge a.basis
    have t := SlideLLL.dimCharge (shifted a)
    have b := SlideLLL.dimCharge (intMatrixRat (installed a))
    dsimp only [n,measureArg]; omega
  have ep := (embeddedFunded (C5.completion a.coeff) Z u (left.trans (le_max_left n c))
    (out.trans (le_max_right n c)) (room.trans (le_max_left n c))).1
  change embeddedPrice a ≤ 4*(max n c+2)^8 at ep
  have start := startFraction a l.fp
  change startUsed a l.fp ≤ 40*(n+2)^8 at start
  change SlideBudget.actual (tidyPath l a) ≤ 8*(c+2)^8 at tp
  rw [tidyBill _ _]; change _ ≤ (64*(n+2)^8-startUsed a l.fp)+64*(c+2)^8
  rcases le_total n c with h|h
  · rw [max_eq_right h] at ep; omega
  · rw [max_eq_left h] at ep; omega

theorem primalPaid {m d hist} (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d hist) (ad : SlideOracleV2.Admissible B) :
    SlidePrimal.fee o B l+SlideOracleV2.extra B ≤ (C5.primal o B).work :=
  primalFromLeaves o B l (SlideLLL.installNumerical _ _ ad) (innerBalance _ _ ad)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
