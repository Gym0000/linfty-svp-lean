import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRun
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservedWindowV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code virtual)

theorem basic_of_endpoint {R} (tail : UniformPreparedSpec.Endpoint R) : SlideOracleV2.BasicResources :=
  SlideOracleV2.basicResources_of_tailEnvelope (fun p B _ hp =>
    UniformBasicTail.tailEnvelope p B hp _ (tail.basic p B hp))

theorem visit_admissible {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    SlideOracleV2.Admissible (visitDual B j) :=
  SlideOracleV2.condition_input B ad _ (prefix_unit B j) (by omega) (Nat.sub_le ..)

/-- On return from the real short call, the new descriptor count and directory
are exactly those that closeChunk consumes. Payloads survive any later writes
outside this newly allocated interval. -/
theorem long_chunk_return {m d} (D : Mat m d) (fp node cur old pk : ℕ) (saved : Fin 7 → ℤ)
    (large : 4 ≤ d) (floor : node+3 ≤ cur) {u} (returned : longResult D fp cur old pk saved u) :
    let c := visitChunk D node cur
    Known [field fp 75 c.queries.length,field fp 76 c.directory,field fp 11 c.stop] u ∧
      DurableDir (c.node+3) c.stop c.directory c.queries u := by
  have atParent := returned.2.1
  have arm : ¬d<4 := by omega
  simp only [visitChunk,childRun,arm,ite_false]
  refine ⟨?_,fun v same => (returned.2.2.2) v (fun i lo hi => same i (by omega) hi)⟩
  exact ⟨atParent.2.1,atParent.2.2.2.2.1,atParent.2.2.2.2.2.1,trivial⟩

theorem small_chunk_return {m d} (D : Mat m d) (node cur : ℕ) (small : d<4) (high : 257<node)
    (floor : node+3 ≤ cur) {u} (record : SlideDurable.Stored cur (cur+5) (SlideHistory.record (@basicMV) D) u) :
    let c := visitChunk D node cur
    DurableDir (c.node+3) c.stop c.directory c.queries u := by
  simp only [visitChunk,childRun,small,ite_true]
  change DurableDir (node+3) (askWork cur m d) cur [SlideHistory.record (@basicMV) D] u
  apply durable_of_packed (zp := cur+5) [SlideHistory.record (@basicMV) D] ⟨record,trivial⟩ (by omega) floor (by omega)
  · simp [askWork]
  · simp [askWork,SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
