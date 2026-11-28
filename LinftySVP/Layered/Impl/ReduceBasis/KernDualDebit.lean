import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveProject
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveChargesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideDualMove
open FasterSVP.GDD26 Preprocessing
open private ShortPage.matrixFits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveProject

theorem firstDebitP {m d hist} (w : Window) (l : SlidePrimal.Layout m d hist) (B : Mat m d)
    (top : work l < w.hi) (mh : m<w.hi) (dh : d<w.hi) (ww : firstWidth B ≤ (w.env 0).width)
    (fee : (arithmeticFee (firstWidth B)).size ≤ (w.env 0).width) :
    let xs := firstMeters l B
    Top.PRule w firstDebit (feeWrites l.fp) ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (firstWidth B)),field l.fp 13 (firstWidth B)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have sum : (xs.map Meter.amount).sum=firstWidth B := by simp [xs,firstMeters,Meter.amount,firstWidth]
  have fits : ∀ x∈xs, InstallWindow.MeterFits w l.fp x := by
    intro x hit
    have amt : x.amount ≤ (w.env 0).width := (List.single_le_sum (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem hit) : x.amount ≤ (xs.map Meter.amount).sum).trans (sum ▸ ww)
    simp only [xs,firstMeters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl <;> apply ShortPage.matrixFits w _ amt <;> dual_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by dsimp only [xs]; dual_meter_room l
  have go := InstallWindow.meterFeeP w xs l.fp (by dual_layout l) (by dual_layout l) fits safe
    (by rw [sum]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ww) (by rw [sum]; exact fee)
  rw [sum] at go
  exact go

theorem secondDebitP {m d hist} (w : Window) (l : SlidePrimal.Layout m d hist) (C : Mat m d) (U V : Change d)
    (old pk : ℕ) (top : work l < w.hi) (mh : m<w.hi) (dh : d<w.hi) (ww : secondWidth C U V ≤ (w.env 0).width)
    (wp : pk.size ≤ (w.env 0).width) (bill : (old+arithmeticFee (secondWidth C U V)).size ≤ (w.env 0).width) :
    let xs := secondMeters l C U V
    Top.PRule w secondDebit (feeWrites l.fp) ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee (secondWidth C U V)),field l.fp 13 (max pk (secondWidth C U V))]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have tr (Y : Change d) : SlideWire.changeGrid Y=(intMatrixRat Y).transpose := rfl
  have sum : (xs.map Meter.amount).sum=secondWidth C U V := by
    simp [xs,secondMeters,Meter.amount,secondWidth,tr,LLL.transpose_width,Nat.add_assoc]
  have fits : ∀ x∈xs, InstallWindow.MeterFits w l.fp x := by
    intro x hit
    have amt : x.amount ≤ (w.env 0).width := (List.single_le_sum (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem hit) : x.amount ≤ (xs.map Meter.amount).sum).trans (sum ▸ ww)
    simp only [xs,secondMeters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> apply ShortPage.matrixFits w _ amt <;> dual_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by dsimp only [xs]; dual_meter_room l
  have go := ShortPage.meterFeeP w xs l.fp old pk (by dual_layout l) (by dual_layout l) fits safe
    (by rw [sum]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ww) wp (by rw [sum]; exact bill)
  rw [sum] at go
  exact go

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
