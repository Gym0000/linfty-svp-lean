import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSuffix
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellControls

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank C5 RegisterBounds
open ArrayAudit (facts)

def moved : Finset ℕ := Finset.Ico 3 10 ∪ holes

private theorem memMoved (i : ℕ) : i∈moved ↔ number i≠i := by
  by_cases h : i ≤ 24
  · interval_cases i <;> decide
  · rw [ConditionBank.high (by omega : 24 < i)]
    simp [moved,holes]; omega

private theorem basicQuiet : (fragment ctl (lowered Mapped.basicCode) 0).all quiet=true := by decide +kernel

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
