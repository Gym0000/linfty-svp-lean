import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortWindowV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5
open ConditionBank (code virtual Aligned)
open ArrayAudit (facts)

/-- The half-rank basic arena is reused by visits. The second summand
reserves the canonical short history, including its rational payloads. -/
def shortCells (m d W : ℕ) : ℕ :=
  (1024 + 64 * 2^(half d)) * (m+d+2)^2 + 64 * (m+d+2)^3 * (W+2)

/-- Intrinsic word allowance, with the caller address added by the budget. -/
def shortWords (m d W : ℕ) : ℕ := (m+d+2)^256 * (W+2)

def shortBudget {m d} (child : ℕ) (D : Mat m d) : Budget :=
  let top := child + shortCells m d (width D)
  ⟨(shortVia (@basicMV) D (half d)).work, top, shortWords m d (width D) + addressBits top + 2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
