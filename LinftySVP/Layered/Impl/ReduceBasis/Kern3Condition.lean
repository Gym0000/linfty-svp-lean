import LinftySVP.Layered.Impl.ReduceBasis.Kern3Any
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Bounds
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueryWidths
import LinftySVP.Layered.Proofs.C5.WidthsExplicitCondition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths
open SlideMemory (reg basis change)

abbrev ArrayRule (w : Window) {m d : ℕ} (p : ℕ) (B : Mat m d) : Prop :=
  Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work

abbrev projectedBasis {a : Input} (A : RationalBasis a.n) (j : Fin a.n) :=
  Top.projectedBlock (rounds A j.val).out j

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
