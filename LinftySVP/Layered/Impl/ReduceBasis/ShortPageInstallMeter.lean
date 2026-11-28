import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallMath
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlideInstall (measureArg tailBasis fullChange changedBasis projectedBasis)
open SlidePlacedInstall (meters)
open private ShortPage.matrixFits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveProject

theorem placedMeterP {m d} (w : Window) (l : SlidePlacedInstall.Layout m d) (arg : SlidePort.Args m d)
    (top : l.work<w.hi) (mh : m<w.hi) (dh : d<w.hi) (total : measureArg arg ≤ (w.env 0).width)
    (fee : (arithmeticFee (measureArg arg)).size ≤ (w.env 0).width) :
    let xs := meters l arg
    Top.PRule w SlideInstall.meterText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (measureArg arg)),field l.fp 13 (measureArg arg)]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have eq : (xs.map Meter.amount).sum=measureArg arg := SlidePlacedInstall.measure l arg
  have fits : ∀ x∈xs, InstallWindow.MeterFits w l.fp x := by
    intro x hx
    have aw : x.amount ≤ (w.env 0).width := (List.single_le_sum (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem hx) : x.amount ≤ (xs.map Meter.amount).sum).trans (eq ▸ total)
    have sw := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := x.amount))).trans aw
    simp only [xs,meters,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · apply ShortPage.matrixFits w _ aw <;> placed_install_bounds l
    · exact ⟨l.coeffHigh,by placed_install_bounds l,by placed_install_bounds l,dh,by placed_install_bounds l,
        by placed_install_bounds l,sw,fun i => (C5.Widths.coeff_word _ i).trans aw⟩
    · apply ShortPage.matrixFits w _ aw <;> placed_install_bounds l
    · apply ShortPage.matrixFits w _ aw <;> placed_install_bounds l
    · apply ShortPage.matrixFits w _ aw <;> placed_install_bounds l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico]; placed_install_bounds l
  have run := InstallWindow.meterFeeP w xs l.fp l.high (by placed_install_bounds l) fits safe
    (by rw [eq]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans total) (eq ▸ fee)
  rw [eq] at run; exact run

theorem installLedger {c : TourRequest} (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let a := SlidePrimal.childArgs (@exactMV) v.operand
    let n := measureArg a
    let t := lll (tailBasis a)
    let z := C5.tidy a.basis (SlideInstall.finalChange a)
    (arithmeticFee n+t.localOps+z.localOps).size ≤ (w.env 0).width ∧
      (max (max n t.peak) z.peak).size ≤ (w.env 0).width := by
  intro a n t z
  obtain ⟨ops,peak⟩ := v.primalWords w fit
  have h : C5.primal (@exactMV) v.operand=C5.query (@exactMV) v.operand >>= C5.install v.operand := rfl
  rw [h] at ops peak
  have bill : (C5.install v.operand a.coeff).localOps.size ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.le_add_left _ _)).trans ops
  have wide : (C5.install v.operand a.coeff).peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (le_max_right _ _)).trans peak
  change (C5.install a.basis a.coeff).localOps.size ≤ _ at bill
  change (C5.install a.basis a.coeff).peak.size ≤ _ at wide
  rw [SlideInstall.install_model] at bill wide
  exact ⟨bill,wide⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
