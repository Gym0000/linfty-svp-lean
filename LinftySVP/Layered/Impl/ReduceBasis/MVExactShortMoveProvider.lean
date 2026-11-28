import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRuleParameter
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedTransaction

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RuleReplay

structure CheckedVisit {o : Oracle} (s : SlideOracleV2.Interface o) (hi : ℕ → ℕ) {m d} (B : Mat m d) : Prop
    extends SlideVisitV2.Visit s hi B where
  pointers : ∀ p, 257 < p → sourceFixed s.code (Represents (ArrayAudit.facts (Rank.seed p B)))

replay_short_rule atMove from SlideVisitV2.atMove replacing [SlideVisitV2.Visit => CheckedVisit]

short_rule_type MoveFamily from SlideVisitV2.move replacing [SlideVisitV2.Visit => CheckedVisit,Paid => FixedPaid]

replay_short_with invokeMove (move : MoveFamily) from SlideVisitV2.invokeMoveV2 replacing [
  SlideVisitV2.Visit => @CheckedVisit,Paid => @FixedPaid,SlideVisitV2.move => @move,
  SlideInvoke.transaction => @Invoke.transaction,Paid.widen => @Tours.widen]

theorem actualVisits {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) :
    let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
    let qs := (C5.slide (@basicMV) D (half d)).calls
    ∀ q∈qs, CheckedVisit s (SlideVisitV2.ceiling s qs) q.basis := by
  intro s qs q hit
  obtain ⟨lo,khi,_⟩ := SlideOracleV2.half_range large
  have old := SlideVisitV2.visit s D ad lo khi (basic_exact _) q hit
  exact ⟨old,fun p hp u entry => basicFixed rb q.basis old.admissible p hp u entry⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
