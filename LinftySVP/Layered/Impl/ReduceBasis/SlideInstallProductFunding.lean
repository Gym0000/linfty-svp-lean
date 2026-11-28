import LinftySVP.Layered.Impl.ReduceBasis.SlideRemainingFunding
import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeFrameFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideInstall (tailBasis finalChange)
open FasterSVP.GDD26 (intMatrixRat)
open SlideOracleV2 (extra)

private theorem positive_width {m d} (B : Mat m d) : 1≤width B := by unfold C5.width; omega

private theorem withProduct {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    (extra a.basis+extra a.basis) + SlideAsk.overhead a.basis a.coeff + SlideInstall.denseFee a.coeff +
      SlideInstall.meterFee a fp + SlideMemory.applyFee m d (width a.basis+width (intMatrixRat (C5.completion a.coeff))) ≤ SlideInstall.debit a.basis a.coeff := by
  let n := SlideInstall.measureArg a
  let t := n+2
  let x := width a.basis+2
  let y := zwidth a.coeff+2
  have split : x+y+1 ≤ t := by
    have h₁ := positive_width (SlideInstall.shifted a)
    have h₂ := positive_width (SlideInstall.tailBasis a)
    have h₃ := positive_width (intMatrixRat (SlideInstall.installed a))
    dsimp [x,y,t,n,SlideInstall.measureArg]; omega
  have rank : d ≤ width a.basis := by unfold C5.width; omega
  have three : 3 ≤ t := by dsimp only [x,y] at split; omega
  let w := width a.basis+width (intMatrixRat (C5.completion a.coeff))
  have rows : m≤n := by dsimp [n,SlideInstall.measureArg,C5.width]; omega
  have cols : d≤n := by dsimp [n,SlideInstall.measureArg,C5.width]; omega
  have bound : w≤n := by dsimp [w,n,SlideInstall.measureArg,SlideInstall.installed]; omega
  have product := SlideShort.applyFee_polynomial rows cols bound
  change SlideMemory.applyFee m d w ≤ 500*t^4 at product
  have controls : SlideInstall.setupFee + SlideTransfer.frameFee true d d ≤ 64*t^2 := by
    calc _ ≤ 64*(d+3)^2 := by
           rw [show SlideInstall.setupFee=204 from by decide]
           simp only [SlideTransfer.frameFee,SlideTransfer.tableFee,SlideTransfer.cellFee,ite_true]; nlinarith
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show d+3 ≤ t by dsimp [x,y] at split; omega) 2)
  have completion := Completion.stepBound_le_fee a.coeff
  change Completion.stepBound d (Completion.magnitude a.coeff).size ≤ 64*y^8 at completion
  have meters := SlideInstall.meterFee_le a fp
  have wrapper := SlideAsk.overhead_le a.basis a.coeff n (by dsimp [n,SlideInstall.measureArg]; omega)
  change SlideInstall.meterFee a fp ≤ 33+500*t^3 at meters
  change SlideAsk.overhead a.basis a.coeff ≤ 300*t^3 at wrapper
  have sq : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 1 ≤ t^3 := Nat.one_le_pow _ _ (by omega)
  have at4 : t^3 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have scale : 1400 ≤ 64*t^3 := by have h := Nat.pow_le_pow_left three 3; norm_num at h; omega
  have admin : 1400*t^4 ≤ 64*t^7 := by
    calc _ ≤ (64*t^3)*t^4 := Nat.mul_le_mul_right _ scale
         _ = _ := by ring
  have share (a : ℕ) (le : a ≤ t) : a^8 ≤ a*t^7 := by
    rw [pow_succ' a 7]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 7)
  have space : x^8 + y^8 + t^7 ≤ t^8 := by
    calc _ ≤ x*t^7 + y*t^7 + t^7 :=
           Nat.add_le_add_right (Nat.add_le_add (share x (by omega)) (share y (by omega))) _
         _ = (x+y+1)*t^7 := by ring
         _ ≤ t*t^7 := Nat.mul_le_mul_right _ split
         _ = _ := by ring
  change (32*x^8+32*x^8) + _ + (SlideInstall.setupFee + Completion.stepBound d (Completion.magnitude a.coeff).size +
    SlideTransfer.frameFee true d d) + SlideInstall.meterFee a fp + SlideMemory.applyFee m d w ≤ 64*t^8
  omega

def startUsed {m d} (a : SlidePort.Args m d) (fp : ℕ) :=
  extra a.basis+SlideAsk.overhead a.basis a.coeff+168+(SlideInstall.denseFee a.coeff+SlideInstall.meterFee a fp)+
    SlideLLL.wrapperFee m (d-1)+applyFee m d (width a.basis+width (intMatrixRat (C5.completion a.coeff)))

/-- The same first install debit now also pays for the complete B·completion,
beside its two outside caller frames, queried advance and dense prefix. -/
theorem fundedStart {m d} (a : SlidePort.Args m d) (fp : ℕ) : startUsed a fp ≤ SlideInstall.debit a.basis a.coeff := by
  have credit := withProduct a fp
  have wrapper := SlideLLL.wrapperReserve a.basis (d-1) (Nat.sub_le ..)
  dsimp only [startUsed]; omega

def embeddedPrice {m d} (a : SlidePort.Args m d) :=
  embedFee d (width (intMatrixRat (C5.completion a.coeff))+
    width (intMatrixRat (embed (d := d) 1 (C5.lll (tailBasis a)).out)))

theorem actualEmbed {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    SlideBudget.actual (embedPath l a) ≤ embeddedPrice a :=
  (SlideBudget.paid_iff _ _).mp (paidEmbedFrame (C5.completion a.coeff) (C5.lll (tailBasis a)).out l.fp l.work _ _ _ 1 20 41 18 23 24 1 l.high
    (by placed_install_bounds l) (by placed_buffer l) (by placed_buffer l) (by placed_buffer l)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Explicit primal balance. Once the selected LLL startup and passes settle,
only its actual Gram block, embedded-product price and actual tidy remain. -/
theorem primalFromLeaves {m d old} (o : Oracle) (B : Mat m d) (l : SlidePrimal.Layout m d old) :
    let a := SlidePrimal.childArgs o B
    let c := l.child
    let T := tailBasis a
    SlideLLL.Numerical (p := c.work) (by have h := c.high; dsimp [Layout.work,SlideInstall.bufferStart,Layout.base]; omega) T →
    SlideBudget.actual (blockPath c a)+embeddedPrice a+SlideBudget.actual (tidyPath c a) ≤
      (SlideInstall.debit a.basis a.coeff-startUsed a c.fp)+(C5.tidy B (finalChange a)).work →
    SlidePrimal.fee o B l+extra B ≤ (C5.primal o B).work := by
  intro a c T lll pay
  apply SlidePrimal.priced o B l lll
  have room := fundedStart a c.fp
  have emb := actualEmbed c a
  change SlideBudget.actual (blockPath c a)+embeddedPrice a+SlideBudget.actual (tidyPath c a) ≤
    (SlideInstall.debit B a.coeff-startUsed a c.fp)+(C5.tidy B (finalChange a)).work at pay
  change startUsed a c.fp ≤ SlideInstall.debit B a.coeff at room
  unfold startUsed at pay room
  change applyFee m d (width a.basis+width (intMatrixRat (C5.completion a.coeff)))+
    SlideBudget.actual (blockPath c a)+SlideBudget.actual (embedPath c a)+SlideBudget.actual (tidyPath c a) ≤
    (SlideInstall.debit B a.coeff-(extra a.basis+SlideAsk.overhead a.basis a.coeff+168+
      (SlideInstall.denseFee a.coeff+SlideInstall.meterFee a c.fp)+SlideLLL.wrapperFee m (d-1)))+(C5.tidy B (finalChange a)).work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
