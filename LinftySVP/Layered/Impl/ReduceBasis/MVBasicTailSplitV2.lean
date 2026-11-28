import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepsFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicProviderV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideSteps

/-! Round 8: the shape of the remaining physical obligation. `TailEnvelope`
follows from two completion-independent fragments with any intermediate
predicate: one for the prepared oracle `Pick.prepared`, one for the ledger
join, the meters and the coefficient transport. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

theorem tailEnvelope_of_fragments {m d} (p : ℕ) (B : Mat m d) {D : Finset ℕ} {Q R : Memory → Prop}
    (prepared : SlideSteps.Fragment Pick.prepared D
      (fun u => Mapped.Saved B (lll B) (Mapped.frame p m d) (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0 u ∧
        Represents (facts (Rank.seed (Mapped.preparedBase (Mapped.frame p m d) d) (applyChange B (lll B).out))) u) Q)
    (rest : SlideSteps.Fragment (seqs [Mapped.joinCost,Mapped.measure,Mapped.transport]) D Q R) :
    TailEnvelope p B := by
  obtain ⟨b,run⟩ := prepared.seq rest
  refine ⟨b,fun w fit u saved seed => ?_⟩
  obtain ⟨v,k,st,_,_,_⟩ := run w fit u ⟨saved,seed⟩
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
