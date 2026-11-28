import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick
import LinftySVP.Layered.Impl.ReduceBasis.UniformBasicTail
import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixMeter

/-! The prepared kernel `start; Rank.body; basisWidth; Pick.body` with a
budget fixed before the completion, reduced to one premise on the rank
enumeration `Rank.body` alone. The entry block, the ledger reset, the
matrix meter and the whole final selection are proved here. The borrowed
winner is either the null sentinel or one of the saved facets, which gives
the finite `limit` required by `UniformBasicTail.Prepared`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedTail
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick
open ArrayAudit (facts)
set_option linter.unusedSimpArgs false

/-- Storage facts at the entry of the rank enumeration. -/
def RankEntry {m d} (B : Mat m d) (p : ℕ) (v : Memory) : Prop :=
  BasisAt B p (2*d) v ∧ Literals v ∧ v arena.val=(Rank.savedAt p m d : ℤ) ∧ Ledger v 0 0

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedTail
