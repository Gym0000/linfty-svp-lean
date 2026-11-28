import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameLookupV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCallerFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLNumericalV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open RegisterBounds

private def lllProgram := fragment ctl (lowered LLL.arrayCode) 0
private def lllTree : Lookup := eval% lookupFor lllProgram matrixEntry
private def lllTable := lllTree.table 3049

private theorem lll_check : checkFrom lllTable holesMask 0 lllProgram=true := by
  change checkFrom (lllTree.table 3049) _ _ _=_
  rw [lookup_correct]
  decide +kernel
private theorem lll_entry : atPC lllTable 0=matrixEntry := by
  change atPC (lllTree.table 3049) 0=matrixEntry
  rw [Lookup.at_table]
  rfl

theorem sharpen_bank_frame {D u v} (fr : SameOutside D u v)
    (kept : ∀ i∈holes, v i=u i) : SameOutside (D \ holes) u v := by
  intro i outside
  by_cases hi : i∈holes
  · exact kept i hi
  · exact fr i (fun hit => outside (Finset.mem_sdiff.mpr ⟨hit,hi⟩))

theorem raw_lll_bank {m d p} (B : Mat m d) (hp : 257<p) :
    let s := C5.lll B
    PaidRule (ConditionBank.code LLL.arrayCode) (LLL.owned p m d \ holes)
      [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 s.localOps,reg 217 s.peak,
        SlideMemory.change (LLL.uBase p m d) s.out] (SlideLLL.arraySteps hp B) := by
  intro s
  change PaidRule LLL.arrayCode _ _ _ _
  obtain ⟨b,go⟩ := SlideLLL.raw B p hp
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bill,fr,out⟩ := go w fit u h
  have entry := matrix_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1)
    ((scalar_holds ..).mp h.2.2.1)
  refine ⟨v,k,st,bill,sharpen_bank_frame fr ?_,out⟩
  intro _ inside
  exact steps_frame st lll_check (lll_entry ▸ entry) (hole_bit inside).1 (hole_bit inside).2

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
