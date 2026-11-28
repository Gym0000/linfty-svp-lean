import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRuleReplay
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedBranch

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideFuel RuleReplay
open private SlideFuel.markedAction from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelReachable
open private SlideFuel.actionPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelPaid
open private SlideFuel.measuredLoop from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelMeasured

def Verified {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (v : View d) (t : Text) (cost : ℕ → Change d → SlideSteps.Ledger → ℕ) :
    ℕ → Change d → SlideSteps.Ledger → Prop
  | 0,_,_ => True
  | n+1,U,s => let q := C5.tour o B k U
    FixedPaid t v.area (marked v U (withCredit s) (n+1))
      (tagged v q.out ((withCredit s).afterRun q) (n+1)) (cost (n+1) U s) ∧
      (q.out.1=true → Verified o B k v t cost n q.out.2 (s.afterRun q))

replay_short_rule widen from Paid.widen replacing [Paid => FixedPaid] := by intros; apply FixedPaid.widen <;> assumption
replay_short_rule seq from Paid.seq replacing [Paid => FixedPaid] := by intros; apply FixedPaid.seq <;> assumption
replay_short_rule yes from Paid.yes replacing [Paid => FixedPaid] := by intros; apply FixedPaid.yes <;> assumption
replay_short_rule no from Paid.no replacing [Paid => FixedPaid] := by intros; apply FixedPaid.no <;> assumption
replay_short_rule done from Paid.done replacing [Paid => FixedPaid] := by intros; apply FixedPaid.done <;> assumption
replay_short_rule more from Paid.more replacing [Paid => FixedPaid] := by intros; apply FixedPaid.more <;> assumption

replay_short_rule mark from SlideFuel.markedAction replacing [Paid => FixedPaid] := by
  intro d v a U s n
  exact FixedPaid.direct (SlideFuel.markedAction v a U s n) (by cases a <;> decide +kernel)

replay_short_rule act from SlideFuel.actionPaid replacing [Paid => FixedPaid] := by
  intro d v a U s n
  exact FixedPaid.direct (SlideFuel.actionPaid v a U s n) (by cases a <;> decide +kernel)

-- Replay the selected tour and the recursive call of the counted controller.
replay_short_rule iterations from SlideFuel.measuredLoop replacing [
  Paid => FixedPaid,Measured => Verified,Paid.widen => widen,Paid.seq => seq,Paid.done => done,
  Paid.more => more,Paid.yes => yes,Paid.no => no,SlideFuel.markedAction => mark,SlideFuel.actionPaid => act]

replay_short_rule controller from SlideFuel.sumPaid replacing [
  Paid => FixedPaid,Measured => Verified,Paid.seq => seq,Paid.widen => widen,
  SlideFuel.markedAction => mark,SlideFuel.measuredLoop => iterations]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
