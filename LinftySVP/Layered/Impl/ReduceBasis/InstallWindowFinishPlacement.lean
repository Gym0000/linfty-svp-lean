import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishContext
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Widths

/-! The last cache descriptor also fits when the tail has no columns. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideInstall

private theorem tail_address_le (p m d : ℕ) (pos : 0 < d) :
    Kern3.addressTop p m (d-1) ≤ ceiling p m d := by
  have inner : LLL.limit p m (d-1) ≤ ceiling p m d := (le_max_left ..).trans (le_max_right ..)
  refine max_le inner ?_
  by_cases empty : d-1=0
  · obtain rfl : d=1 := by omega
    apply le_trans _ (le_max_left ..)
    simp only [Nat.reduceSub,LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,
      SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG,
      Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    omega
  · apply le_trans _ inner
    unfold LLL.limit
    omega

/-- All install-side inputs to a Kern3 register rule at the placed tail
base, with the wider cache descriptor included at rank zero. -/
theorem tail_parameters {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hf : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := roundArgs A j
    let p := finishBase args fp
    let B := Widths.installTail (Top.roundBlock A j)
    ∃ hp : 257 < p, Kern3.addressTop p a.n ((a.n-j.val)-1) ≤ w.hi ∧
      LLL.initialFuel B ≤ w.hi ∧ 2 ≤ (w.env 0).width ∧ a.n ≤ w.hi ∧
      stdWidth a ≤ (w.env 0).width ∧ SlideLLL.Numerical hp B := by
  intro args p B
  have g := geometry a fp _ _ hf le_rfl (Nat.sub_le ..) w fit
  have hp : 257 < p := by
    obtain ⟨_,_,_,_⟩ := (seedRoom args fp)
    obtain ⟨_,_,_,_,_,_⟩ := (offsets (SlidePort.scratchBase fp args .install) a.n (a.n-j.val))
    dsimp only [p,finishBase]; omega
  have hi : fp+page a.n a.S ≤ w.hi := fit.1
  exact ⟨hp,(tail_address_le _ _ _ (by omega)).trans (g.2.2.2.2.le),(tail_fuel_in_page reach j).trans (by omega),
    (by change 2 ≤ w.width+(max w.hi 0).size+2; omega),g.2.1.le,std_fit fit,
    SlideLLL.installNumerical hp args ⟨by omega,Nat.sub_le ..,Widths.projected_rank reach j⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
