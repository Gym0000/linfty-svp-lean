import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleDomainV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEmptyScanTime
import LinftySVP.Layered.Impl.ReduceBasis.MVExecutedCount
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepresentatives
import LinftySVP.Layered.Impl.ReduceBasis.MVRankResult
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionInitial
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedModel

/-! The dense initialization and the first empty scan from RB4-F at full
column rank. Each prefix pays these two specific loops from its own filter
sorting debit, leaving at least half that debit for the remaining work. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.parity_surjective from LinftySVP.Layered.Proofs.C5.Cost

theorem representatives_length {m d} {B : Mat m d} {L : List (Coeff d)}
    (cover : Representatives B 0 L) : 2^d ≤ L.length := by
  classical
  have sub : Finset.range (2^d) ⊆ (L.map parity).toFinset := by
    intro i hi
    obtain ⟨z,hz⟩ := C5.parity_surjective (d := d) i (Finset.mem_range.mp hi)
    obtain ⟨v,hv,eq,_⟩ := cover z
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,eq.trans hz⟩)
  simpa only [Finset.card_range,List.length_map] using
    (Finset.card_le_card sub).trans (List.toFinset_card_le (L.map parity))

def initialScans (rank : ℕ) := 10 + 23 * 2^rank

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
