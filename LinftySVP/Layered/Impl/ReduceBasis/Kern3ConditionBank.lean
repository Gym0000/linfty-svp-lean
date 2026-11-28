import LinftySVP.Layered.Impl.ReduceBasis.Kern3Condition
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublicKernelsV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open MV MV.Exact
open SlideMemory (reg basis change)
open private MV.Exact.public_frame from LinftySVP.Layered.Impl.ReduceBasis.MVExactPublicKernelsV4

abbrev BankArrayRule (w : Window) {m d : ℕ} (p : ℕ) (B : Mat m d) : Prop :=
  Top.PRule w (MV.ConditionBank.code LLL.arrayCode) (LLL.owned p m d \ MV.Exact.RegisterBounds.holes)
    [reg 160 m,reg 161 d,reg 164 p,basis p B]
    [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
      change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work

/-- Recover the seven protected parent registers from the same physical return. -/
theorem conditionBank_of_array {w : Window} {p m d : ℕ} (B : Mat m d) (hp : 257 < p)
    (kernel : ArrayRule w p B) : BankArrayRule w p B :=
  MV.Exact.public_frame kernel (MV.Exact.raw_lll_bank B hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
