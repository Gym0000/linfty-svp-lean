import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceWords
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceFootprint

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort

def sourceFixed (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u, P u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u)
    (⟨0,u,false,0,0⟩ : State) indirect

theorem sourceAccess_of_fixed {base top X t P} (owned : ∀ u, P u →
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State)
      (addressedIn (parentArea base top))) (fixed : sourceFixed t P) (word : sourceWords X t P) :
    sourceAccess (Face.bankArea ∪ Finset.Ico base top) X t P := by
  intro u pre j bound v reach live i fetch
  have addr := owned u pre j bound v reach live i fetch
  have fix := fixed u pre j bound v reach live i fetch
  have size := word u pre j bound v reach live i fetch
  cases i with
  | load d a => exact ⟨fix,size _ (by simp [operands])⟩
  | store a b => exact ⟨fix,owned_of_fixed addr fix,size _ (by simp [operands])⟩
  | jmpPos r _ => exact size _ (by simp [operands])
  | _ => trivial

theorem calledAccess_of_fixed (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let t := SlideSelectedV2.called (SlideOracleV2.basicProvider basic)
    sourceFixed t (Known (openingOut l D)) →
      sourceAccess (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) (shortBudget₂ child D).width
        t (Known (openingOut l D)) :=
  fun h => sourceAccess_of_fixed (calledPointers basic D large ad child high) h (calledWords basic D large ad child high)

theorem suffixAccess_of_fixed (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let P := WithHistory l (live l low D r) r.calls
    sourceFixed (basicSuffix Mapped.basicCode) P →
      sourceAccess (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) (shortBudget₂ child D).width
        (basicSuffix Mapped.basicCode) P :=
  fun h => sourceAccess_of_fixed (suffixPointers basic D large ad child high) h (suffixWords D large ad child high)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
