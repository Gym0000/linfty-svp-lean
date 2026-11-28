import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeterList
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowRuns

/-! The five install meters and their actual debit publication fit the
explicit public budget on every reachable round. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known Meter Journal)
open SlideInstall
open private SlideInstall.meterRoom from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal

theorem arithmeticFee_bits (n : ℕ) : (arithmeticFee n).size ≤ 7+8*(n+2) := by
  have bound : arithmeticFee n ≤ 2^(6+8*(n+2)) := by
    unfold arithmeticFee
    rw [show 6+8*(n+2)=6+(n+2)*8 by omega,pow_add,pow_mul]
    exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n+2)).le 8)
  have h := Nat.size_le_size bound
  rw [Nat.size_pow] at h
  omega

theorem measure_bounds {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    (measureArg args).size ≤ stdWidth a ∧ (arithmeticFee (measureArg args)).size ≤ stdWidth a := by
  intro args
  have hx := Widths.two a
  have hm := Widths.dimension a
  have b := Widths.projected_power reach j
  have z := Widths.select_power hx _ (Widths.projected_rank reach j) (by omega) hm ((Nat.sub_le a.n j.val).trans hm) b
  have ws := Widths.install_matrices reach j
  have sumBound (x b z c t u : ℕ) (hx : 2 ≤ x) (hb : b ≤ x^462) (hz : z ≤ x^502)
      (hc : c ≤ x^542) (ht : t ≤ x^590) (hu : u ≤ x^518) :
      b+z+c+t+u ≤ x^600 := by c5_matrix_bound hx
  have total : measureArg args ≤ (Widths.scale a)^600 :=
    sumBound _ _ _ _ _ _ hx b z ws.completed ws.tail ws.completion
  have size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := measureArg args))
  have feeBound (x n : ℕ) (hx : 2 ≤ x) (hn : n ≤ x^600) : 7+8*(n+2) ≤ x^610 := by c5_matrix_bound hx
  exact ⟨size.trans (Widths.std total (by decide)),
    (arithmeticFee_bits _).trans (Widths.std (feeBound _ _ hx total) (by decide))⟩

theorem meters_fit {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    ∀ x∈meters args fp, MeterFits w fp x := by
  intro args
  let d := a.n-j.val
  let sp := SlidePort.scratchBase fp args .install
  have room := geometry a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out hp le_rfl (Nat.sub_le ..) w fit
  have mh := room.2.1
  have dh : d < w.hi := room.2.2.1
  have bh : bufferStart sp a.n d < w.hi := room.2.2.2.1
  have X := std_fit fit
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom args fp
  change SlidePort.outputBase fp a.n d+2*(d*d) ≤ sp at oc
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets sp a.n d
  have ws := Widths.install_matrices reach j
  have wb : width args.basis ≤ stdWidth a := Widths.projected_width_std reach j
  have wz : zwidth args.coeff ≤ stdWidth a := Widths.selected_width_std reach j
  have wc : width (shifted args) ≤ stdWidth a := Widths.std ws.completed (by decide)
  have wt : width (tailBasis args) ≤ stdWidth a := Widths.std ws.tail (by decide)
  have wu : width (SlideWire.changeGrid (installed args)) ≤ stdWidth a := by
    rw [show SlideWire.changeGrid (installed args)=(intMatrixRat (installed args)).transpose from rfl,LLL.transpose_width]
    exact Widths.std ws.completion (by decide)
  have sz (n : ℕ) (h : n ≤ stdWidth a) : n.size ≤ (w.env 0).width :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))).trans (h.trans X)
  have mat {r c} (B : Mat r c) (h : width B ≤ stdWidth a) :
      ∀ i j, Rational.Width (B i j) (w.env 0).width :=
    fun i j => Kern.width_mono (Widths.entry_of_width B h i j) X
  dsimp only [d,sp] at bh oc cu ux xt tl le ew dh
  have spLo : fp+96 ≤ sp := by dsimp only [sp]; omega
  have spHi : sp < w.hi := by dsimp only [sp]; dsimp only [bufferStart] at bh; omega
  intro x hx
  simp only [meters,List.mem_cons,List.not_mem_nil,or_false] at hx
  dsimp only [sp] at spLo spHi
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by omega,by omega,by omega,by omega,mh,dh,by omega,by omega,sz _ wb,mat _ wb⟩
  · exact ⟨by omega,by omega,by omega,dh,by omega,by omega,sz _ wz,
      fun i => ((Widths.coeff_word _ i).trans wz).trans X⟩
  · exact ⟨by omega,by omega,by omega,by omega,mh,dh,by omega,by omega,sz _ wc,mat _ wc⟩
  · exact ⟨by omega,by omega,by omega,by omega,mh,by omega,by omega,by omega,sz _ wt,mat _ wt⟩
  · exact ⟨by omega,by omega,by omega,by omega,dh,dh,by omega,by omega,sz _ wu,mat _ wu⟩

theorem meter_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    Runs w meterText (Known (projected args fp)) (afterMeter args fp).At := by
  intro args
  apply recover (SlideMemory.uniformPaid (paidMeter args fp hp))
  have geometry := geometry a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out hp le_rfl (Nat.sub_le ..) w fit
  have bounds := measure_bounds reach j
  have rule := meterFeeP w (meters args fp) fp hp (by have := geometry.1; omega)
    (meters_fit reach j fp hp w fit) (SlideInstall.meterRoom args fp hp).2
    (by rw [meters_sum]; exact bounds.1.trans (std_fit fit))
    (by rw [meters_sum]; exact bounds.2.trans (std_fit fit))
  intro u h
  apply (ofPFrag rule).safety u
  exact Journal.read (j := Journal.entry (projected args fp))
    (fun _ hx => SlideMemory.known_of_mem h hx) (by slide_read_sources)

theorem meterSafety4 : MeterSafety4 := by
  intro a A reach j fp hp w fit
  exact (meter_reachable reach j fp hp w fit).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open InstallWindow

/-- Allocation through metering is unconditional. Only the exact original
numerical suffix remains to be supplied in the explicit install window. -/
theorem installWindowRuns4_of_finishSafety (last : FinishSafety4) : InstallWindowRuns4 :=
  installWindowRuns4_of_stageSafety meterSafety4 last

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
