import LinftySVP.Layered.Impl.ReduceBasis.MVBasicRankVisitDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicEntryBudgetV2
import LinftySVP.Layered.Impl.Grid.Link

/-! The resource premise of the dense basic text, split into two independent
halves: one completion-independent address/width envelope (no step count),
and the actual instruction count on every completion of the seed. Unlike an
audited `MVTrace.Trail`, neither half refers to a concrete execution. The
front (both copies, the selected LLL, the basic head, the save and the rank
seed) already has a uniform budget, so only the text after the last seed
store needs an envelope. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

/-- One address bound and one word width for all completions of the seed. -/
def BasicEnvelope {m d} (p : ℕ) (B : Mat m d) : Prop :=
  ∃ b : Budget, ∀ w, b.fits w → ∀ u : Memory, Represents (facts (Rank.seed p B)) u →
    ∃ v j, Steps w Mapped.basicCode u v j

/-- The step field of the envelope is irrelevant: the frozen fee bounds the
exact count of every completion, and the count of a run is unique. -/
theorem basicCost_of_envelope {m d} (p : ℕ) (B : Mat m d) (env : BasicEnvelope p B)
    (count : ∀ u : Memory, Represents (facts (Rank.seed p B)) u →
      Executed.count Mapped.basicCode u ≤ (query (@basicMV) B).work+extra B) : BasicCostAt p B := by
  obtain ⟨b,run⟩ := env
  refine ⟨⟨(query (@basicMV) B).work+extra B,b.top,b.width⟩,fun w fit u pre => ?_⟩
  obtain ⟨v,j,st⟩ := run w ⟨fit.1,fit.2⟩ u pre
  have le := count u pre
  rw [Executed.of_steps st] at le
  exact ⟨v,j,st,le,le⟩

/-- The count half of `basicCost_of_core_funding`, for every completion. -/
theorem basic_count_of_funding {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (fund : let q := BasicPreparation.scratch p m d
      let t := Mapped.preparedBase (Mapped.frame p m d) d
      let C := applyChange B (lll B).out
      ∀ mid : Memory, BasisAt C t (2*d) mid → mid 168=(Rank.savedAt t m d : ℤ) →
        SlideLLL.arraySteps (p := q) (by dsimp [q,BasicPreparation.scratch]; omega) B+Executed.count Pick.prepared mid ≤
          (lll B).work+(svpPrepared C).work+arithmeticFee (width B+zwidth (basicMV B).out))
    (u : Memory) (pre : Represents (facts (Rank.seed p B)) u) :
    Executed.count Mapped.basicCode u ≤ (query (@basicMV) B).work+extra B := by
  let q := BasicPreparation.scratch p m d
  let C := applyChange B (lll B).out
  have high : 257<q := by dsimp [q,BasicPreparation.scratch]; omega
  obtain ⟨l,_,_,mid,_,data,_,_,_,mat,arena,bound⟩ := Mapped.basic_count_split p B hp u pre
  have first := copied_lll_count B high data
  have both := fund mid mat arena
  have pooled := Mapped.pooled (@basicMV) B (lll B) rfl
  change (query (@basicMV) B).work=(lll B).work+(svpPrepared C).work+
    arithmeticFee (Mapped.widthArg B (lll B).out)+arithmeticFee (width B+zwidth (basicMV B).out) at pooled
  change SlideLLL.arraySteps high B + Executed.count Pick.prepared mid ≤ (lll B).work+(svpPrepared C).work+_ at both
  omega

theorem basicCost_of_envelope_rank {m d} (p : ℕ) (B : Mat m d) (ad : Admissible B) (hp : 257<p)
    (env : BasicEnvelope p B)
    (rank : let t := Mapped.preparedBase (Mapped.frame p m d) d
      let C := applyChange B (lll B).out
      ∀ b : Memory, BasisAt C t (2*d) b → b 168=(Rank.savedAt t m d : ℤ) → Literals b → Ledger b 0 0 →
        Executed.count Rank.body b ≤ (rankFacets d C).work+arithmeticFee (width B+zwidth (basicMV B).out)) :
    BasicCostAt p B := by
  apply basicCost_of_envelope p B env
  apply basic_count_of_funding p B hp
  intro q t C mid mat arena
  have hq : 257<q := by dsimp [q,BasicPreparation.scratch]; omega
  have lll := SlideLLL.settled hq B (SlideLLL.numerical hq B ad.independent)
  have full : FasterSVP.GDD26.FullColRank C :=
    FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent _ (lll_unit B)
  obtain ⟨b,mc,ar,lit,zero,upper⟩ := Pick.prepared_count_rank C ad.positive full mat arena
  have charged := rank b mc ar lit zero
  change Executed.count Rank.body b ≤ (rankFacets d C).work+arithmeticFee _ at charged
  rw [svpPrepared,Run.work_bind]
  omega

/-- `basicCost_of_rank_visits` without an audited trace. -/
theorem basicCost_of_envelope_visits {m d} (p : ℕ) (B : Mat m d) (ad : Admissible B) (hp : 257<p)
    (env : BasicEnvelope p B)
    (funds : Rank.VisitFees (applyChange B (lll B).out) (Mapped.preparedBase (Mapped.frame p m d) d)
      (arithmeticFee (width B+zwidth (basicMV B).out))) : BasicCostAt p B := by
  apply basicCost_of_envelope_rank p B ad hp env
  intro t C b mat ar lit cash
  exact Rank.body_of_visit_fees C ad.positive funds b mat ar lit cash

/-- Everything after the last store into the prepared seed. -/
def basicRest : Text := seqs [Pick.prepared,Mapped.joinCost,Mapped.measure,Mapped.transport]

theorem basic_regroup : Grid.Link.Equiv (.seq Mapped.basicFront basicRest) Mapped.basicCode := by
  intro pc
  simp only [Mapped.basicFront,Mapped.basicCode,Mapped.tail,basicRest,seqs,List.foldr_cons,List.foldr_nil,
    Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,List.append_nil,
    List.append_assoc,Nat.add_zero,Nat.add_assoc]

/-- The remaining physical premise: one envelope for the prepared SVP, the
ledger join, the meters and the coefficient transport, from every memory the
uniform front can produce. -/
def TailEnvelope {m d} (p : ℕ) (B : Mat m d) : Prop :=
  ∃ b : Budget, ∀ w, b.fits w → ∀ u : Memory,
    Mapped.Saved B (lll B) (Mapped.frame p m d) (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0 u →
    Represents (facts (Rank.seed (Mapped.preparedBase (Mapped.frame p m d) d) (applyChange B (lll B).out))) u →
    ∃ v j, Steps w basicRest u v j

theorem envelope_of_tail {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (tail : TailEnvelope p B) :
    BasicEnvelope p B := by
  obtain ⟨b₁,front⟩ := Mapped.basic_front_paid B p hp
  obtain ⟨b₂,rest⟩ := tail
  refine ⟨b₁.join b₂,fun w fit u pre => ?_⟩
  obtain ⟨f₁,f₂⟩ := Budget.fits_join.mp fit
  obtain ⟨a,i,st,_,_,saved,seed⟩ := front w f₁ u pre
  obtain ⟨v,j,go⟩ := rest w f₂ a saved seed
  exact ⟨v,_,Grid.Link.steps basic_regroup (st.seq go)⟩

/-- `BasicResources` now needs exactly the tail envelope and the per-rank
visit fees, for every admissible input. -/
theorem basicResources_of_tails
    (tails : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p → TailEnvelope p B)
    (funds : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p →
      Rank.VisitFees (applyChange B (lll B).out) (Mapped.preparedBase (Mapped.frame p m d) d)
        (arithmeticFee (width B+zwidth (basicMV B).out))) : BasicResources :=
  fun p B ad hp => basicCost_of_envelope_visits p B ad hp (envelope_of_tail p B hp (tails p B ad hp)) (funds p B ad hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
