import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoordinateWidths
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBounds
import LinftySVP.Layered.Proofs.C5.WidthsExplicitTail
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpec

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths ShortPage Preprocessing FasterSVP.GDD26
open FasterSVP.GDD26.A4Math
open private C5.ColumnBound C5.SlideState C5.columnBound_mono C5.input_columns
  from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem shortFinalState {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D) :
    C5.SlideState D (slide (@basicMV) D (half d)).out
      (2*width D+(SlideInner.bitsOfVolume D (half d)+1)*((d+3)*(2*d+1))) := by
  obtain ⟨lo,hi,_⟩ := SlideOracleV2.half_range large
  rw [SlideInner.slideModel]
  exact loop_state (@basicMV) D ad.independent lo hi (basic_exact _) _ 1
    ⟨by simp,by rw [C5.ArithmeticProof.initial_basis]; exact C5.input_columns D _ le_rfl⟩

/-- Includes the final projection as a record with the returned change.
Discarded dual proposals remain in the ordinary occurrence list. -/
private theorem records {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    MoveRecord (@basicMV) D (2*width D+(SlideInner.bitsOfVolume D (half d)+1)*((d+3)*(2*d+1))) q := by
  obtain ⟨lo,hi,kd⟩ := SlideOracleV2.half_range large
  rw [SlideShort.model] at hit
  rcases List.mem_append.mp hit with inner|last
  · exact slide_records (@basicMV) D ad.independent lo hi (basic_exact _) q inner
  obtain rfl := List.mem_singleton.mp last
  exact ⟨_,0,half d,false,shortFinalState D large ad,by omega,rfl⟩

theorem shortStatePowers {m d x e} (hx : 2≤x) (D : Mat m d) (ad : SlideOracleV2.Admissible D)
    (U : Change d) (st : C5.SlideState D U (2*width D+(SlideInner.bitsOfVolume D (half d)+1)*((d+3)*(2*d+1))))
    (hm : m≤x) (hd : d≤x) (wd : width D ≤ x^e) :
    width (applyChange D U) ≤ x^(e+68) ∧ width (intMatrixRat U) ≤ x^(e+68) := by
  have fuel : SlideInner.bitsOfVolume D (half d)+1 ≤ 6*width D*d+2 := short_rounds_bound D ad
  have mag : 2*width D+(SlideInner.bitsOfVolume D (half d)+1)*((d+3)*(2*d+1)) ≤ x^(e+20) := calc
    _ ≤ 2*width D+(6*width D*d+2)*((d+3)*(2*d+1)) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx
  simpa only [Nat.max_eq_right (show e≤e+20 by omega),Nat.add_assoc] using
    change_power hx D ad.independent U hm hd wd (C5.columnBound_mono st.2 mag)

private theorem recordPower {m d x e} (hx : 2≤x) (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (hm : m≤x) (hd : d≤x) (wd : width D ≤ x^e) (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    width q.basis ≤ x^(e+156) := by
  obtain ⟨U,i,r,side,st,inside,rfl⟩ := records D large ad q hit
  have rank := fullColRank_mul_intMatrix D ad.independent U st.1
  have block := block_power hx _ rank hm hd (shortStatePowers hx D ad U st hm hd wd).1 i r inside
  cases side with
  | false => exact raise hx block (by omega)
  | true => exact reverse_dual_power hx _ (block_rank _ rank i r inside) hm (show r≤x by omega) block

private theorem basicCoeffPower {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    zwidth (basicMV B).out ≤ x^(e+40) := by
  have radius := isShortest_norm_le_radius (basic_exact d B pos le_rfl rank) (col_mem_lattice B ⟨0,pos⟩)
    (rank.ne_zero _) (C5.input_columns B _ le_rfl _)
  apply (UniformPrepared.ModelWidths.coeff_of_norm B rank wb _ radius).trans
  unfold UniformPrepared.ModelWidths.digitBound SlideGramSize.inverseWidth
  c5_matrix_bound hx

/-- The reference width occurs to the first power. The change of logarithm
base costs one power of the dimension factor, also for small encodings. -/
private theorem linearize {x W k : ℕ} (hx : 2≤x) (z : ℕ)
    (law : ∀ e, W ≤ x^e → z ≤ x^(e+k)) : z ≤ x^(k+1)*(W+2) := by
  let e := Nat.log x (W+2)
  have hi := Nat.lt_pow_succ_log_self (show 1<x by omega) (W+2)
  have up := law (e+1) (show W ≤ x^(e+1) by exact (Nat.le_add_right _ 2).trans hi.le)
  calc
    z ≤ x^((k+1)+e) := by rwa [show k+1+e=e+1+k by omega]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self x (by omega))

theorem short_query_words {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    let x := m+d+2
    let W := width D
    width q.basis ≤ x^157*(W+2) ∧ zwidth (basicMV q.basis).out ≤ x^197*(W+2) ∧
    width (applyChange q.basis (lll q.basis).out) ≤ x^215*(W+2) := by
  intro x W
  have hx : 2≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  obtain ⟨qm,hr,_,_,dom⟩ := shortQueryDimensions D large ad q hit
  have basis := fun e (hw : W≤x^e) => recordPower hx D large ad (by (dsimp [x]; omega)) hd hw q hit
  refine ⟨linearize (k := 156) hx _ basis,linearize (k := 196) hx _ ?_,linearize (k := 214) hx _ ?_⟩
  · intro e hw
    exact basicCoeffPower hx q.basis dom.independent dom.positive qm hr (basis e hw)
  · intro e hw
    exact (lll_output_power hx q.basis dom.independent qm hr (basis e hw)).1

/-- Sufficient intrinsic law on rb's actual prepared-kernel resource family. -/
theorem short_prepared_words {R : UniformPreparedResources}
    (law : ∀ {i j} (B : Mat i j), SlideOracleV2.Admissible B → R.words B ≤ (i+j+2)^41*width B)
    {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    R.words (applyChange q.basis (lll q.basis).out) ≤ shortWords m d (width D) := by
  let C := applyChange q.basis (lll q.basis).out
  obtain ⟨_,_,_,dim,dom⟩ := shortQueryDimensions D large ad q hit
  have cd : SlideOracleV2.Admissible C :=
    ⟨dom.positive,dom.columns_le_rows,fullColRank_mul_intMatrix _ dom.independent _ (lll_unit _)⟩
  have wc := (short_query_words D large ad q hit).2.2
  calc
    _ ≤ (q.rows+q.rank+2)^41*width C := law C cd
    _ ≤ (m+d+2)^41*((m+d+2)^215*(width D+2)) := Nat.mul_le_mul (Nat.pow_le_pow_left dim 41) wc
    _ = _ := by rw [←Nat.mul_assoc,←pow_add]; rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
