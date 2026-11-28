import LinftySVP.Layered.Impl.ReduceBasis.MVExactTailV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepsFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5
open private Mapped.pick_count from LinftySVP.Layered.Impl.ReduceBasis.MVBasicCountSplitV2

/-- The actual mapped tail is paid from prepared SVP, the mapped arithmetic
debit and the v2 allowance of the original input. No conditioner work or
query-wrapper debit is spent here. -/
theorem tail_count {m d c up fp dir n} (B : Mat m d) (s : Run (Change d))
    (ad : SlideOracleV2.Admissible B) (unit : IsUnit s.out.det) {u : Memory}
    (room : Mapped.Room c up fp m d) (input : Mapped.Input B s c up fp dir n u) :
    Executed.count Mapped.tail u ≤ (svpPrepared (applyChange B s.out)).work +
      arithmeticFee (Mapped.widthArg B s.out) + SlideOracleV2.extra B := by
  let C := applyChange B s.out
  let p := Mapped.preparedBase fp d
  have full : FasterSVP.GDD26.FullColRank C :=
    FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent s.out unit
  have high : 257 < fp := by have := room.cHigh; have := room.basisEnd; omega
  obtain ⟨mid,_,mat,arena,choice⟩ := Mapped.pick_count B s room input
  obtain ⟨b,mb,ab,lb,zero,pick⟩ := Pick.prepared_count_rank C ad.positive full mat arena
  have visits := Rank.visit_of_stages C p 0 full (Rank.stages_of_reps C p (Rank.repsFees_of_rank C p full))
  have rank := Rank.body_of_visit_fees C ad.positive visits b mb ab lb zero
  have prepared : Executed.count Pick.prepared mid ≤ (svpPrepared C).work := by
    rw [svpPrepared,Run.work_bind]
    omega
  obtain ⟨a,first,_,selected⟩ := Mapped.selected_path B s room input
  obtain ⟨z,bill,_,charged⟩ := Mapped.costs_path B s high room.uHigh selected
  obtain ⟨v,product,_,_⟩ := Mapped.transport_path B s room.uHigh room.changeEnd charged
  have meters := Mapped.meters_funded B s high room.uHigh selected
  have transport := Mapped.transport_count B s room.uHigh room.changeEnd charged
  have admin := SlideOracleV2.mapped_admin_credit B
  let last := product.seq (Physical.skip _)
  let suffix := Physical.append (xs := [Mapped.joinCost,Mapped.measure])
    (ys := [Mapped.transport]) bill last
  change Executed.count (seqs (Mapped.pickParts++[Mapped.joinCost,Mapped.measure,Mapped.transport])) u ≤ _
  rw [Executed.append_count (xs := Mapped.pickParts) (ys := [Mapped.joinCost,Mapped.measure,Mapped.transport]) first suffix]
  change _+Executed.count (seqs ([Mapped.joinCost,Mapped.measure]++[Mapped.transport])) a ≤ _
  rw [Executed.append_count (xs := [Mapped.joinCost,Mapped.measure]) (ys := [Mapped.transport]) bill last]
  change _+(_+Executed.count (.seq Mapped.transport .skip) z) ≤ _
  rw [Executed.seq product (Physical.skip _),Executed.skip]
  change Executed.count (seqs Mapped.pickParts) u ≤ _ at choice
  change Executed.count Pick.prepared mid ≤ (svpPrepared (applyChange B s.out)).work at prepared
  omega

theorem exact_tail_steps {m d c up fp dir w u v j} (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (room : Mapped.Room c up fp m d)
    (input : Mapped.Input B (conditioner B) c up fp dir (conditioner B).calls.length u)
    (path : Steps w Mapped.tail u v j) :
    j ≤ (svpPrepared (applyChange B (conditioner B).out)).work +
      arithmeticFee (Mapped.widthArg B (conditioner B).out) + SlideOracleV2.extra B := by
  have paid := tail_count B (conditioner B) ad (conditioner_unit B ad.independent) room input
  rwa [Executed.of_steps path] at paid

/-- Precise remaining allowance for the conditioner plus exactInputs:
the tail has already been paid, and the query arithmetic remains available. -/
theorem exact_balance {m d} (B : Mat m d) :
    (conditioner B).work + arithmeticFee (width B+zwidth (exactMV B).out) +
      ((svpPrepared (applyChange B (conditioner B).out)).work +
        arithmeticFee (Mapped.widthArg B (conditioner B).out) + SlideOracleV2.extra B) =
      (query (@exactMV) B).work+SlideOracleV2.extra B := by
  rw [Mapped.pooled (@exactMV) B (conditioner B) rfl]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
