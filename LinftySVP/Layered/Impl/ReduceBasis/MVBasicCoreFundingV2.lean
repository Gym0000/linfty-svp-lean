import LinftySVP.Layered.Impl.ReduceBasis.MVBasicCountSplitV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLArrayFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem copied_lll_count {m d p} (B : Mat m d) (hp : 257<p) {u : Memory} (pre : BasisCopy.Output B p u) :
    Executed.count LLL.arrayCode u ≤ SlideLLL.arraySteps hp B := by
  let l := LLL.layout p m d hp (fun _ => none)
  let a := LLL.bare B
  apply Executed.paid (SlideLLL.arrayPaid hp B)
  apply SlideArray.entry l _ _ _ (SlideArray.heads u pre.rows pre.rank pre.src)
  rintro ((k|k)|k) z hit
  · cases k with
    | basis i j => obtain rfl : B i j=z := Option.some.inj hit; exact SlideWire.toPairs _ _ _ pre.words i j
    | _ => contradiction
  · cases k <;> simp [a,LLL.bare,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
  · cases k <;> contradiction

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
