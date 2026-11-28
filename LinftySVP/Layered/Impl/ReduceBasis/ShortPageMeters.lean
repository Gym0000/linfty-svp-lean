import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeterList
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSuffixWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageProjected
import LinftySVP.Layered.Impl.ReduceBasis.TopFillPeak
import LinftySVP.Layered.Impl.ReduceBasis.PlacementsWords

/-! Public window for the five final measurements and the retained slide ledger. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort
open InstallWindow (MeterFits)
attribute [local irreducible] C5.slide C5.shortVia C5.query C5.arithmeticFee C5.width

theorem std_in_page {a : Input} {fp : ℕ} {w : Window}
    (fit : (Placements.pageBudget a fp 0).fits w) : stdWidth a ≤ (w.env 0).width := by
  have h := fit.2
  change stdWidth a+addressBits (fp+page a.n a.S)+2 ≤ _ at h
  omega

theorem suffix_ledger {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let r := slide (@exactMV) B k
    let q := query (@exactMV) (projected (@exactMV) B k)
    (r.localOps+q.localOps+arithmeticFee (measure (@exactMV) B k)).size ≤ stdWidth a ∧
      (max r.peak q.peak).size ≤ stdWidth a := by
  intro B k r q
  let F := shortVia (@exactMV) B k
  have wide : F.work.size ≤ stdWidth a := Placements.short_work_std reach j large
  have pk : F.peak ≤ F.work := Top.FillPeak.shortGood (@exactMV) (fun M => Top.FillPeak.exactGood M) B k
  have h := model (@exactMV) B k
  have a1 := congrArg Run.localOps h
  have a2 := congrArg Run.peak h
  change F.localOps = r.localOps+q.localOps+arithmeticFee _ at a1
  change F.peak = max (max r.peak q.peak) _ at a2
  exact ⟨(Nat.size_le_size (a1 ▸ (Nat.le_add_right ..))).trans wide,
    (Nat.size_le_size ((le_max_left ..).trans (a2 ▸ pk))).trans wide⟩

theorem meters_fit {m d k hist} (w : Window) (l : Layout m d k hist) (o : Oracle)
    (B : Mat m d) (top : l.work < w.hi) (hm : m < w.hi) (hd : d < w.hi) (hk : k < w.hi)
    (wide : measure o B k ≤ (w.env 0).width) : ∀ x ∈ meters l o B, MeterFits w l.fp x := by
  intro x hit
  have amount : x.amount ≤ (w.env 0).width := by
    apply le_trans _ wide
    rw [←measured l o B]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hit)
  simp only [meters,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> dsimp only [MeterFits,Meter.amount] at amount ⊢
  all_goals (repeat' apply And.intro) <;> first
    | exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans amount
    | exact C5.Widths.entry_of_width _ amount
    | exact fun i => (C5.Widths.coeff_word _ i).trans amount
    | short_layout l

theorem meter_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := C5.slide (@exactMV) B k
    let q := C5.query (@exactMV) (projected (@exactMV) B k)
    let old := r.localOps+q.localOps
    let pk := max r.peak q.peak
    let n := measure (@exactMV) B k
    ∀ w, (Placements.pageBudget a fp 0).fits w →
      Top.PRule w meterText (feeWrites l.fp)
        ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++(meters l (@exactMV) B).flatMap (Meter.args l.fp))
        [field l.fp 12 (old+arithmeticFee n),field l.fp 13 (max pk n)] (meterCost l (@exactMV) B) := by
  intro B k l r q old pk n w fit
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have dim : a.n < w.hi := by nlinarith
  have kd : k ≤ a.n-j.val := (block_range large).2.2
  have cap := std_in_page fit
  have amount : n ≤ (w.env 0).width :=
    (C5.Widths.std (suffix_widths reach j large).2.2 (by decide)).trans cap
  have one := meters_fit w l (@exactMV) B (by nlinarith) dim (by omega) (show k < w.hi by omega) amount
  have safe : Safe (meterWrites l.fp) ((meters l (@exactMV) B).flatMap (Meter.args l.fp)) := by
    simp only [meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
    all_goals short_meter_bounds l
  obtain ⟨bill,peak⟩ := suffix_ledger reach j large
  have sum := measured l (@exactMV) B
  have frame : l.fp+50 < w.hi := by
    have h := l.ask.frameEnd
    change l.fp+96 ≤ l.work at h
    nlinarith
  change (List.map Meter.amount (meters l (@exactMV) B)).sum = n at sum
  have run := ShortPage.meterFeeP w (meters l (@exactMV) B) l.fp old pk l.high frame one safe
    (by rw [sum]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans amount) (peak.trans cap) (by rw [sum]; exact bill.trans cap)
  rw [sum] at run
  exact run

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
