import LinftySVP.Layered.Impl.ReduceBasis.UniformMappedTail
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicTailSplitV2

/-! The remaining basic-provider premise is one prepared fragment with its
real saved frame, selected-vector contents and a finite borrowed address. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformBasicTail
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (facts)

def Prepared {m d} (p : ℕ) (B : Mat m d) (limit : ℕ) : Prop :=
  let fp := Mapped.frame p m d
  let up := LLL.uBase (BasicPreparation.scratch p m d) m d
  Fragment Pick.prepared (Mapped.tailWrites fp m d)
    (fun u => Mapped.Saved B (lll B) fp up 0 0 u ∧
      Represents (facts (Rank.seed (Mapped.preparedBase fp d) (applyChange B (lll B).out))) u)
    (UniformMappedTail.Input B (lll B) fp up 0 0 limit)

theorem tailEnvelope {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (limit : ℕ)
    (prepared : Prepared p B limit) : SlideOracleV2.TailEnvelope p B := by
  have room := Mapped.basicRoom p m d hp
  exact SlideOracleV2.tailEnvelope_of_fragments p B prepared
    (UniformMappedTail.fragment B (lll B) (Mapped.frame p m d)
      (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0 limit room.uHigh room.changeEnd)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformBasicTail
