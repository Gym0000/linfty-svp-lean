import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservePackage
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

theorem reserve_visit_work_room {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    visitWork p B j + 9*reserveSlice m d (width B) ≤ reserveTop p B := by
  have node := reserve_frontier_room p B ad hp hj.le
  have planes : visitWork p B j ≤ visitNode p B j + _ := reserve_planes (visitNode p B j) m d (d-j) (width B) (Nat.sub_le ..)
  omega

/-- Both physical projections of the actual large child fit simultaneously.
The short program contributes its own address bits at cur + 7. -/
theorem reserve_short_budget {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    CoveredBy (shortBudget (visitWork p B j+7) (visitDual B j)) (reserveStar.budget p B) := by
  let child := visitWork p B j+7
  let D := visitDual B j
  have room := reserve_visit_work_room p B ad hp hj
  have span := reserve_short_cells B ad j
  have seven := reserve_slice_seven m d (width B)
  have top : child+shortCells m (d-j) (width D) ≤ reserveTop p B := by dsimp only [child,D]; omega
  exact ⟨top, Nat.add_le_add_right (Nat.add_le_add (reserve_short_words B ad j) (Nat.size_le_size top)) 2⟩

/-- Original basic packet, its mapped frame, and a full dense prepared
allowance above that frame. This extra room permits use of relative_bounds. -/
theorem reserve_small_frame {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    let r := d-j
    let q := askWork (visitWork p B j) m r
    Mapped.frame q m r + 64*2^r*(m+r+2)^2 ≤ reserveTop p B := by
  intro r q
  let s := reserveSlice m d (width B)
  have rd : r≤d := Nat.sub_le ..
  have parent := reserve_visit_work_room p B ad hp hj
  have packet : q ≤ visitWork p B j + s := reserve_ask _ m d r _ rd
  have next := reserve_ask q m d r (width B) rd
  have scratch : BasicPreparation.scratch q m r ≤ q+s := by
    change q+2*(m*r) ≤ q+reserveSlice m d (width B)
    unfold askWork at next
    omega
  have mapped : Mapped.frame q m r ≤ BasicPreparation.scratch q m r+s := reserve_lll _ m d r _ rd
  have arena : 64*2^r*(m+r+2)^2 ≤ s := reserve_basic_cells m _ rd
  change visitWork p B j+9*s ≤ reserveTop p B at parent
  omega

private theorem prepared_cover {R : UniformPreparedResources} {m r rows d} {D : Mat m r} {B : Mat rows d}
    {p fp up dir n limit} {t : Run (Change r)} (spec : UniformPreparedSpec R D t fp up dir n limit)
    (space : fp + 64*2^r*(m+r+2)^2 ≤ reserveTop p B)
    (word : R.words (applyChange D t.out) ≤ reserveWords rows d (width B)) :
    limit ≤ reserveTop p B ∧ CoveredBy (R.atFrame D t fp) (reserveStar.budget p B) := by
  obtain ⟨top,lim,wide⟩ := spec.relative_bounds
  exact ⟨lim.trans space,top.trans space,
    wide.trans (Nat.add_le_add_right (Nat.add_le_add word (Nat.size_le_size space)) 2)⟩

theorem reserve_small_prepared {R : UniformPreparedResources} (kernel : UniformPreparedSpec.Endpoint R)
    {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B) (hp : 257<p) {j : ℕ} (hj : j<d) :
    let D := visitDual B j
    let q := askWork (visitWork p B j) m (d-j)
    let fp := Mapped.frame q m (d-j)
    R.words (applyChange D (lll D).out) ≤ reserveWords m d (width B) →
      preparedPointerLimit fp (applyChange D (lll D).out) ≤ reserveTop p B ∧
      CoveredBy (R.atFrame D (lll D) fp) (reserveStar.budget p B) := by
  intro D q fp words
  have high : 257<q := by
    have h := visit_work_high p B hp hj.le
    dsimp only [q,askWork]; omega
  have room := Mapped.basicRoom q m (d-j) high
  exact prepared_cover (kernel D (lll D) fp _ 0 0 room.uHigh room.changeEnd)
    (reserve_small_frame p B ad hp hj) words

theorem reserve_tail_prepared {R : UniformPreparedResources} (kernel : UniformPreparedSpec.Endpoint R)
    {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B) (hp : 257<p) :
    let l := reserveStar.layout p B
    let fp := exitFrame l m d
    R.words (applyChange B (conditioner B).out) ≤ reserveWords m d (width B) →
      preparedPointerLimit fp (applyChange B (conditioner B).out) ≤ reserveTop p B ∧
      CoveredBy (R.atFrame B (conditioner B) fp) (reserveStar.budget p B) := by
  intro l fp words
  let up := p+2*m*d+96
  have hu : 257<up := by dsimp [up]; omega
  have room : up+2*(d*d) ≤ fp := (visit_separation p B (reserveTop p B)).trans (Nat.le_add_right ..)
  have space := (Nat.add_le_add_left (reserve_basic_cells m (width B) (Nat.le_refl d)) fp).trans
    (reserve_exit_room p B ad hp)
  exact prepared_cover (kernel B (conditioner B) fp up l.directory (conditioner B).calls.length hu room) space words

/-- The intrinsic kernel law already consumed by the short provider. The
pointwise covers above also accept any tighter bound for the selected call. -/
abbrev ReservePreparedWordLaw (R : UniformPreparedResources) : Prop :=
  ∀ {i j} (C : Mat i j), SlideOracleV2.Admissible C → R.words C ≤ (i+j+2)^41*width C

theorem reserve_prepared_words {R : UniformPreparedResources} (law : ReservePreparedWordLaw R)
    {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) :
    R.words (applyChange B (conditioner B).out) ≤ reserveWords m d (width B) ∧
      ∀ j<d, let D := visitDual B j
        R.words (applyChange D (lll D).out) ≤ reserveWords m d (width B) := by
  let x := m+d+2
  have hx : 0<x := by dsimp [x]; omega
  have tail := law (applyChange B (conditioner B).out) (SlideOracleV2.admissible_of_rank _ ad.positive
    (FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent _ (conditioner_unit B ad.independent)))
  constructor
  · apply tail.trans
    calc
      _ ≤ x^41*(x^16*(width B+2)) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ 2).trans (reserve_prefix_width B ad d))
      _ = x^(41+16)*(width B+2) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ x^304*(width B+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx (by decide))
  · intro j hj D
    have inner := visit_admissible B ad hj
    have prep := law (applyChange D (lll D).out) (SlideOracleV2.admissible_of_rank _ inner.positive
      (FasterSVP.GDD26.fullColRank_mul_intMatrix D inner.independent _ (lll_unit D)))
    have after := reserve_prefix_width D inner 0
    rw [Condition.emptyPrefix D 0 (Or.inl rfl)] at after
    have dim : m+(d-j)+2 ≤ x := by dsimp [x]; omega
    have mid : width (applyChange D (lll D).out) ≤ x^16*(x^16*(width B+2)) :=
      ((Nat.le_add_right _ 2).trans after).trans (Nat.mul_le_mul (Nat.pow_le_pow_left dim _) (reserve_dual_width B ad j))
    calc
      _ ≤ x^41*(x^16*(x^16*(width B+2))) := prep.trans (Nat.mul_le_mul (Nat.pow_le_pow_left dim _) mid)
      _ = x^(41+16+16)*(width B+2) := by
        rw [← Nat.mul_assoc (x^41) (x^16), ← Nat.mul_assoc (x^41*x^16) (x^16),
          ← pow_add x 41 16, ← pow_add x (41+16) 16]
      _ ≤ x^304*(width B+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx (by decide))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
