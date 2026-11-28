import LinftySVP.Layered.Impl.ReduceBasis.Kern3DualWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageProjection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths

theorem addressTop_of_pos {p m d T : ℕ} (pos : 0 < d) (lim : LLL.limit p m d ≤ T) :
    addressTop p m d ≤ T := by
  apply max_le lim
  unfold LLL.limit at lim
  omega

/-- Fuel fits even at the maximal short-page LLL exponent, independently of the arena base. -/
theorem fuel_in_page {a : Input} {m d} (B : Mat m d) (rank : FullColRank B) (dim : d ≤ scale a)
    (wb : width B ≤ (scale a)^665) : LLL.initialFuel B ≤ page a.n a.S := by
  have est := fuel_explicit B rank
  have power : 4*(6*width B*d*d+2) ≤ (scale a)^677 := by c5_matrix_bound (two a)
  let x := a.n+a.S+2
  have high : (scale a)^677 ≤ x^(2*677) := by rw [pow_mul]; exact Nat.pow_le_pow_left (ShortPage.scale_upper a) _
  have pad : x^(2*677) ≤ x^2048 := Nat.pow_le_pow_right (by dsimp only [x]; omega) (by decide)
  exact est.trans (power.trans (high.trans (pad.trans ((Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a.n))))))

theorem shortDualLLLRegsP (w : Window) {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) {m d} (P : Mat m d) (full : FullColRank P)
    (hit : SlideHistory.record (@exactMV) (reverseDual P) ∈
      (shortVia (@exactMV) (projectedBasis A j) (blockLength (a.n-j.val))).calls)
    {fp p : ℕ} (hp : 257 < p) (lim : LLL.limit p m d ≤ w.hi) (fit : (Placements.pageBudget a fp 0).fits w) :
    ArrayRule w p (dualBasis (@exactMV) P) := by
  obtain ⟨hm,hd,wb⟩ := shortDual_power reach j large P full hit
  let C := dualBasis (@exactMV) P
  have rank := dualBasis_rank (@exactMV) P full
  have fuel := fuel_in_page C rank hd wb
  have cap : fp+page a.n a.S ≤ w.hi := fit.1
  obtain ⟨hq,hk,_⟩ := block_range large
  have ad := SlideOracleV2.shortVia_calls (@exactMV) _ (SlideOracleV2.round_suffix A reach.1.1 j) _
    hq hk (mv_exact _) _ hit
  have room := addressTop_of_pos (show 0 < d from ad.positive) lim
  have wide := ShortPage.std_in_page fit
  apply lllRegsP_any w C p hp (SlideLLL.numerical hp C rank)
    (startWidths_of_power C rank hm hd wb (by decide) (max_le room (by omega)) (window_bits w) wide)
  intro n M U ops pk v
  exact ⟨(visitBounds_of_power C rank hm hd wb (by decide) wide n M U ops pk v).1,
    _,_,ShortPage.visit_widths v rank hm hd wb (by decide) w fit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
