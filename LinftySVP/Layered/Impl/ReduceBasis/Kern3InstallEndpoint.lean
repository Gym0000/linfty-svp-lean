import LinftySVP.Layered.Impl.ReduceBasis.Kern3Install
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishContext

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths SlideInstall

theorem installAddress {p m d : ℕ} (pos : 0 < d) : addressTop p m (d-1) ≤ SlideInstall.ceiling p m d := by
  have tail : LLL.limit p m (d-1) ≤ SlideInstall.ceiling p m d := (le_max_left ..).trans (le_max_right ..)
  apply max_le tail
  by_cases h : 0 < d-1
  · apply le_trans _ tail
    unfold LLL.limit
    omega
  obtain rfl : d=1 := by omega
  apply le_trans _ (le_max_left ..)
  simp [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,
    SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
