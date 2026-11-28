import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLinearLayers
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearEndpoint
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedProviderV3

/-! Uniform prepared endpoint with the original physical program, step field and layout. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem rankEnumRuns₂ {m d : ℕ} (B : Mat m d) (p : ℕ) (i : Fin d) (hp : 257<p) (j ops pk : ℕ) :
    let r := i.val
    let C := Rank.subbasis B (r+1) i.isLt
    let V := (Rank.prefixResult B r i.isLt.le).out
    let n := 2^(r+1)
    let tb := Rank.workAt p m d
    let tp := Layer.pointAt tb (r+1) n
    let cp := Layer.scratch tb m (r+1) n
    enumCallRuns₂ (initCols C) (Layer.targetValue C j) V p (2*d) tp (Rank.savedAt p m d) cp ops pk (Rank.limit p m d) := by
  intro r C V n tb tp cp
  let sv := Rank.savedAt p m d
  let T := Rank.limit p m d
  have more : r<d := i.isLt
  have hs : 257<sv := by dsimp [sv,Rank.savedAt]; omega
  have area : tb≤tp := by dsimp [tp,Layer.pointAt,Layer.joinedAt]; omega
  have toEnd : tp+2*m=cp := rfl
  have cap : V.length≤2*2^r := Rank.rank_size (Rank.subbasis B r more.le)
  have pow := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) more.le)
  have packed : sv+V.length*r≤tb := Nat.add_le_add_left (Nat.mul_le_mul (cap.trans pow) more.le) _
  have layout : Walk.Arrangement (initCols C) V p (2*d) tp sv cp (cp+r) := by
    refine ⟨by omega,?_,toEnd.le,by omega,le_rfl⟩
    intro row col
    have before : p+row.val*(2*d)+2*col.val+1<sv := Rank.matrix_before p row (⟨col.val,col.isLt.trans more⟩:Fin d)
    omega
  have pitch : 2*d≤UniformVEnumIn.enumTop m r cp := rankEnumPitchFits p more
  obtain ⟨D,actual⟩ := UniformVEnumIn.enumUniformIn_of_stride_le₂ (initCols C) (Layer.targetValue C j) V p (2*d) tp sv cp ops pk layout pitch
  have bounds : Layer.repsEnd tb m (r+1) n≤T := (Rank.heap_bounds (p:=p) (m:=m) (nums:=0) more (Nat.zero_le _)).1
  have childTop : UniformVEnumIn.enumTop m r cp≤T := (Layer.end_bounds tb m r n).2.trans ((le_max_left ..).trans bounds)
  intro w top words e pre
  have fits : (UniformVEnumIn.enumBudget₂ (initCols C) (Layer.targetValue C j) V p (2*d) tp sv cp ops pk).fits w := by
    refine ⟨childTop.trans top,?_⟩
    exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size childTop) _) 2).trans words
  obtain ⟨f,k,run,_⟩ := actual w fits e pre
  exact ⟨f,k,run⟩

noncomputable def layerBounds₂ : RankStepBounds where
  steps := fun p B i => layerBounds.steps p B i
  words := fun {m d} B i =>
    let q := i.val+1
    let C := Rank.subbasis B q i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    Layers.repeatWords₂ C P.out (layerFuel C) (Layers.initial C (2^q) P.localOps P.peak)

/-- Each recursive enum child is covered at the unmodified full row pitch;
done-true and exhausted paths have no outstanding enum obligation. -/
theorem rankEnumSites₂ {m d : ℕ} (B : Mat m d) (p : ℕ) (i : Fin d) (hp : 257<p) :
    let C := Rank.subbasis B (i.val+1) i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let n := 2^(i.val+1)
    ∀ (k : ℕ) (st : Layers.Model i.val),
      Layers.EnumSites₂ C P.out p (2*d) (Rank.savedAt p m d) (Rank.workAt p m d) n (Rank.limit p m d) k st := by
  intro C P n k
  induction k with
  | zero => intro st; trivial
  | succ k ih =>
    intro st _
    let q := Layers.test C st
    exact ⟨rankEnumRuns₂ B p i hp st.index (st.ops+q.localOps) (max st.peak q.peak),ih _⟩

theorem layersValid₂ (en : UniformPreparedChild.EnumUniform) : layerBounds₂.Layers := by
  intro m d p B i hp r C P n sv tb T w fit a frame table idx fuel targetA cash
  have more : r<d := i.isLt
  have pos : 0<d := by omega
  have pitch := (rankRoom (m:=m) hp pos).2.2.1
  have geom : Layer.repsEnd tb m (r+1) n≤T := (Rank.heap_bounds (p:=p) (m:=m) (nums:=0) more (Nat.zero_le _)).1
  have extent := (Layer.end_bounds tb m r n).2.trans ((le_max_left ..).trans geom)
  let st := Layers.initial C n P.localOps P.peak
  have ready : Layers.Ready C P.out p (2*d) sv tb n (layerFuel C) st a :=
    ⟨frame,table,by simp [st,Layers.initial],idx,fuel,targetA,cash⟩
  exact Layers.loopOfEnum₂ C P.out P.localOps P.peak en pitch (by omega) extent w fit.1 fit.2 le_rfl
    (rankEnumSites₂ B p i hp _ st) a ready

noncomputable def preparedWords₂ {m d} (C : Mat m d) : ℕ :=
  if d=0 then zeroWords m else
    max (layerBounds₂.ofLayers.ofRepresentatives.maxWords C) (max (basisMeterWords C) (finalPickWords C))

noncomputable def preparedResources₂ : UniformPreparedResources :=
  .ofBounds (fun t C => preparedSteps t C) (fun C => preparedWords₂ C)

private theorem rankSteps_eq {m d} (t : ℕ) (C : Mat m d) :
    layerBounds₂.ofLayers.ofRepresentatives.rankSteps t C = layerBounds.ofLayers.ofRepresentatives.rankSteps t C := by
  simp only [RankStepBounds.rankSteps,RankStepBounds.maxSteps,RankStepBounds.ofRepresentatives,
    RankStepBounds.ofLayers,layerBounds₂]

theorem preparedResources₂_eq : resourcesOfRepresentatives layerBounds₂.ofLayers = preparedResources₂ := by
  unfold resourcesOfRepresentatives resources preparedResources₂
  refine congrArg₂ (@UniformPreparedResources.ofBounds) ?_ ?_
  · funext m d t C
    simp only [preparedSteps,rankSteps_eq]
  · rfl

/-- All matrices and placements, including the zero-rank entry. -/
theorem preparedEndpoint₂ : UniformPreparedSpec.Endpoint preparedResources₂ := by
  rw [← preparedResources₂_eq]
  exact endpointOfLayers layerBounds₂ (layersValid₂ UniformVEnum.enumUniform)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
