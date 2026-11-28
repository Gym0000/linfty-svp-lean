import LinftySVP.Layered.Proofs.QuotientUniform

/-! The occurrence moments of the unrestricted merge in the layered model. -/

noncomputable section

namespace LinftySVP.Layered.Main

open Algorithm Model Moments
open scoped Classical ENNReal NNReal BigOperators

private theorem idealCoin_eq_coin {q₀ : ℚ} (hq₀ : 0 ≤ q₀) (hq₁ : q₀ ≤ 1) :
    idealCoin q₀ = (Merge.coin ⟨(q₀ : ℝ), by exact_mod_cast hq₀⟩
      (by
        change (q₀ : ℝ) ≤ (1 : ℝ)
        exact_mod_cast hq₁)).pmf := by
  have hnum := Rat.num_nonneg.mpr hq₀
  have hnat : q₀.num.natAbs = q₀.num.toNat := by omega
  have hu : @Grid.uniformPMF (Fin q₀.den) _ ⟨⟨0, q₀.den_pos⟩⟩ =
      Random.uniformFin q₀.den q₀.den_pos := by
    apply PMF.ext
    intro i
    simp only [Grid.uniformPMF_apply, Fintype.card_fin, Random.uniformFin,
      FasterSVP.GDD26.uniformFin_apply]
  have hr : idealCoin q₀ = Random.rationalBernoulli q₀.num.toNat q₀.den q₀.den_pos := by
    rw [idealCoin, idealIndex_eq_map_fin q₀.den_pos, PMF.map_comp, hu,
      Random.rationalBernoulli, hnat]
    rfl
  have hrat : (q₀.num.toNat : ℚ) / q₀.den = q₀ := by
    have he : (q₀.num.toNat : ℚ) = q₀.num := by exact_mod_cast Int.toNat_of_nonneg hnum
    rw [he, Rat.num_div_den]
  have hle : q₀.num.toNat ≤ q₀.den := by
    exact_mod_cast (div_le_one (show (0 : ℚ) < q₀.den by exact_mod_cast q₀.den_pos)).mp
      (hrat.trans_le hq₁)
  have hreal : (q₀.num.toNat : ℝ) / q₀.den = (q₀ : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) hrat
  have hleReal : (q₀.num.toNat : ℝ) / q₀.den ≤ 1 := by
    rw [hreal]
    exact_mod_cast hq₁
  unfold Merge.coin
  rw [hr, rationalBernoulli_eq_leafCoin _ _ _ hle (by positivity) hleReal]
  congr 2

private def atom {α : Type*} (a b : α) : ℝ := if b = a then 1 else 0

private theorem expect_atom {α : Type*} (p : FiniteLaw α) (a : α) :
    p.expect (atom a) = (p.pmf a).toReal := by
  rw [FiniteLaw.expect_eq_tsum, tsum_eq_single a]
  · simp [atom]
  · intro b hb
    simp [atom, hb]

/-- A traversal of distinct IDs can read exactly its own coordinates of the
independent pair coins, in traversal order. -/
private theorem coins_restrict {I : Type*} [Fintype I] {m : ℕ} (e : Fin m ↪ I)
    (q₀ : ℝ≥0) (hq : q₀ ≤ 1) :
    ((Merge.identityCoins q₀ hq).pmf.map (fun b i => b (e i))) =
      (Merge.coins q₀ hq m).pmf := by
  apply PMF.ext
  intro bs
  let p := Merge.identityCoins (I := I) q₀ hq
  let s := (Finset.univ : Finset (Fin m)).map e
  let f (i : Fin m) (v : Bool) := if v = bs i then (1 : ℝ) else 0
  let g (i : I) (v : Bool) :=
    if h : ∃ j, e j = i then f (Classical.choose h) v else 1
  have hg (j : Fin m) : g (e j) = f j := by
    have hj : ∃ k, e k = e j := ⟨j, rfl⟩
    funext v
    simp only [g, dite_eq_left hj, e.injective (Classical.choose_spec hj)]
  have g_one (i : I) (hi : i ∉ s) : g i = fun _ => 1 := by
    have h : ¬ ∃ j, e j = i := by
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp [g, h]
  have prod_extend (φ : I → (Bool → ℝ) → ℝ)
      (hφ : ∀ i, φ i (fun _ => 1) = 1) :
      (∏ i, φ i (g i)) = ∏ j, φ (e j) (f j) := by
    rw [← Finset.prod_subset (Finset.subset_univ s)
      (fun i _ hi => (congrArg (φ i) (g_one i hi)).trans (hφ i)), Finset.prod_map]
    simp only [hg]
  have prod_atom (b : Fin m → Bool) :
      (∏ i, f i (b i)) = atom bs b := by
    by_cases h : b = bs
    · simp [atom, f, h]
    · have h' : ∃ i, b i ≠ bs i := by
        by_contra! he
        exact h (funext he)
      obtain ⟨i, hi⟩ := h'
      rw [atom, ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  apply (ENNReal.toReal_eq_toReal_iff'
    ((p.map (fun b i => b (e i))).pmf.apply_ne_top bs)
    ((Merge.coins q₀ hq m).pmf.apply_ne_top bs)).mp
  rw [← expect_atom (p.map (fun b i => b (e i))) bs, ← expect_atom (Merge.coins q₀ hq m) bs,
    FiniteLaw.expect_map]
  calc
    _ = p.expect (fun b => ∏ i, g i (b i)) := by
      apply FiniteLaw.expect_congr
      intro b _
      simpa only [Function.comp_apply] using
        (prod_atom (fun i => b (e i))).symm.trans
          (prod_extend (fun i k => k (b i)) (fun _ => rfl)).symm
    _ = (Merge.coins q₀ hq m).expect (fun b => ∏ i, f i (b i)) := by
      rw [Merge.expect_identityCoins_product, Merge.expect_coins_product]
      exact prod_extend (fun _ k => (Merge.coin q₀ hq).expect k)
        (fun _ => FiniteLaw.expect_const _ _)
    _ = (Merge.coins q₀ hq m).expect (atom bs) :=
      FiniteLaw.expect_congr _ (fun b _ => prod_atom b)

private def thinningStep {I α : Type*} (coin : PMF Bool) (value : I → α)
    (acc : PMF (List α)) (i : I) : PMF (List α) :=
  acc.bind fun xs => coin.map fun keep => if keep then xs ++ [value i] else xs

private theorem fold_thinning_bind {I α β : Type*} (coin : PMF Bool) (value : I → α)
    (ids : List I) (p : PMF β) (f : β → PMF (List α)) :
    ids.foldl (thinningStep coin value) (p.bind f) =
      p.bind (fun a => ids.foldl (thinningStep coin value) (f a)) := by
  induction ids generalizing f with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.foldl_cons]
    rw [show thinningStep coin value (p.bind f) i =
          p.bind (fun a => thinningStep coin value (f a) i) by
            simp only [thinningStep, PMF.bind_bind]]
    exact ih _

private def retained {I α : Type*} (ids : List I) (value : I → α)
    (b : Fin ids.length → Bool) : List α :=
  (List.ofFn fun i => if b i then some (value (ids.get i)) else none).filterMap id

private theorem fold_thinning_coins {I α : Type*} (q₀ : ℝ≥0) (hq : q₀ ≤ 1)
    (value : I → α) (ids : List I) (xs : List α) :
    ids.foldl (thinningStep (Merge.coin q₀ hq).pmf value) (PMF.pure xs) =
      (Merge.coins q₀ hq ids.length).pmf.map (fun b => xs ++ retained ids value b) := by
  induction ids generalizing xs with
  | nil => simp [Merge.coins, FiniteLaw.pure, retained, PMF.pure_map]
  | cons i ids ih =>
    rw [List.foldl_cons, show thinningStep (Merge.coin q₀ hq).pmf value (PMF.pure xs) i =
        (Merge.coin q₀ hq).pmf.bind
          (fun b => PMF.pure (if b then xs ++ [value i] else xs)) by
            simp only [thinningStep, PMF.pure_bind, PMF.map, Function.comp_def]]
    rw [fold_thinning_bind]
    simp_rw [ih]
    simp only [List.length_cons, Merge.coins, FiniteLaw.map, FiniteLaw.prod, FiniteLaw.bind,
      PMF.map, PMF.bind_bind]
    apply congrArg (Merge.coin q₀ hq).pmf.bind
    funext b
    apply congrArg (Merge.coins q₀ hq ids.length).pmf.bind
    funext tail
    cases b <;> simp [retained, List.ofFn_succ, List.append_assoc] <;> rfl

private theorem retained_restrict {I α : Type*} (ids : List I) (value : I → α)
    (b : I → Bool) :
    retained ids value (fun i => b (ids.get i)) = (ids.filter b).map value := by
  induction ids with
  | nil => simp [retained]
  | cons i ids ih =>
    cases h : b i <;>
      simp [retained, List.ofFn_succ, h, ← ih]

private theorem fold_thinning_identity {I α : Type*} [Fintype I]
    (q₀ : ℝ≥0) (hq : q₀ ≤ 1) (value : I → α) (ids : List I) (hids : ids.Nodup) :
    ids.foldl (thinningStep (Merge.coin q₀ hq).pmf value) (PMF.pure []) =
      (Merge.identityCoins q₀ hq).pmf.map (fun b => (ids.filter b).map value) := by
  let e : Fin ids.length ↪ I := (hids.getEquiv ids).toEmbedding.trans (Function.Embedding.subtype _)
  have he (i : Fin ids.length) : e i = ids.get i := rfl
  rw [fold_thinning_coins, ← coins_restrict e, PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, he, List.nil_append, retained_restrict]

private def projected {n : ℕ} {δ : ℚ} (L : OccurrenceList (Grid.grid n δ)) : List (Vec n) :=
  L.toList.map Subtype.val

private theorem ofList_toList {α : Type*} (L : OccurrenceList α) :
    OccurrenceList.ofList L.toList = L := by
  obtain ⟨k, f⟩ := L
  change OccurrenceList.mk (List.ofFn f).length (List.ofFn f).get = OccurrenceList.mk k f
  have he (m : ℕ) (h : m = k) :
      OccurrenceList.mk m (fun i => f (Fin.cast h i)) = OccurrenceList.mk k f := by
    subst m
    rfl
  rw [show (List.ofFn f).get = fun i => f (Fin.cast List.length_ofFn i) from
    funext (List.get_ofFn f)]
  exact he _ _

private theorem ofList_projected {n : ℕ} {δ : ℚ} (L : OccurrenceList (Grid.grid n δ)) :
    OccurrenceList.ofList (projected L) = L.map Subtype.val := by
  have h : projected L = (L.map Subtype.val).toList := by
    simp [projected, OccurrenceList.toList, OccurrenceList.map, List.map_ofFn, Function.comp_def]
  rw [h, ofList_toList]

private theorem idealMerge_grid {n : ℕ} (d : GridData n) (j : ℕ)
    (L T : OccurrenceList (Grid.grid n d.delta))
    (p : ℝ≥0) (hp : p ≤ 1) (hcoin : idealCoin (q n) = (Merge.coin p hp).pmf) :
    idealMerge d j (projected L) (projected T) =
      (Search.InternalWork.gridRetrievalLaw (rationalWidth n d.ell (j+1))
        (rationalWidth n d.ell j) p hp L T).pmf.map projected := by
  let R := rationalWidth n d.ell (j+1)
  let S := rationalWidth n d.ell j
  let ids := Search.InternalWork.gridCandidateIds R L T
  let good (i : L.ID × T.ID) := Merge.gridAccept R S (L.value i.1) (T.value i.2)
  let value (i : L.ID × T.ID) : Vec n := (L.value i.1).val - (T.value i.2).val
  let scan (X Y : OccurrenceList (Vec n)) :=
    (Search.InternalWork.candidatePairIds X Y (ternary R)).foldl (fun acc i =>
      if eligible R S (X.value i.1) (Y.value i.2) then
        thinningStep (idealCoin (q n)) (fun j : X.ID × Y.ID => X.value j.1 - Y.value j.2) acc i
      else acc) (PMF.pure [])
  change scan (OccurrenceList.ofList (projected L)) (OccurrenceList.ofList (projected T)) = _
  rw [ofList_projected, ofList_projected]
  change ids.foldl (fun acc i => if good i then thinningStep (idealCoin (q n)) value acc i
    else acc) (PMF.pure []) = _
  rw [List.foldl_ite_left, hcoin, fold_thinning_identity _ _ _ _
    ((Search.InternalWork.gridCandidateIds_nodup R L T).filter good)]
  change _ = (((Merge.identityCoins p hp).pmf.map
    (Search.InternalWork.gridRetrievalOutput R S L T)).map projected)
  rw [PMF.map_comp]
  apply congrArg ((Merge.identityCoins p hp).pmf.map)
  funext b
  simp only [Function.comp_apply, Search.InternalWork.gridRetrievalOutput,
    Search.InternalWork.retrievalOutput, projected, OccurrenceList.toList_ofList, List.map_map]
  change ((ids.filter good).filter b).map value =
    (Search.InternalWork.retainedPairIds L T (Search.InternalWork.gridCategory R)
      (Merge.gridAccept R S) b).map value
  unfold Search.InternalWork.retainedPairIds
  rw [List.filter_filter]
  congr 1
  apply congrArg (fun pred => ids.filter pred)
  funext i
  cases b i <;> by_cases h : Merge.gridAccept R S (L.value i.1) (T.value i.2) <;>
    simp [good, h]

private theorem finite_pure {α : Type*} (a : α) : (PMF.pure a).support.Finite :=
  (FiniteLaw.pure a).finite_support

private theorem finite_map {α β : Type*} {p : PMF α} (h : p.support.Finite) (f : α → β) :
    (p.map f).support.Finite := (FiniteLaw.map ⟨p, h⟩ f).finite_support

private theorem finite_bind {α β : Type*} {p : PMF α} (h : p.support.Finite)
    {f : α → PMF β} (hf : ∀ a, (f a).support.Finite) : (p.bind f).support.Finite :=
  ((FiniteLaw.mk p h).bind (fun a => ⟨f a, hf a⟩)).finite_support

private theorem finite_foldl {α ι : Type*} (step : PMF α → ι → PMF α)
    (hstep : ∀ p i, p.support.Finite → (step p i).support.Finite)
    (ids : List ι) (p : PMF α) (hp : p.support.Finite) :
    (ids.foldl step p).support.Finite := by
  induction ids generalizing p with
  | nil => exact hp
  | cons i ids ih => exact ih _ (hstep p i hp)

private theorem finite_idealIndex (m : ℕ) : (idealIndex m).support.Finite := by
  cases m with
  | zero => exact finite_pure 0
  | succ m => exact finite_map (Set.toFinite _) Fin.val

private theorem finite_idealLeaf {n : ℕ} (d : GridData n) (c : Vec n) :
    (Model.idealLeaf d c).support.Finite := by
  unfold Model.idealLeaf
  dsimp only
  generalize idealCoin (proposals d / (⌈proposals d⌉₊ : ℕ)) = coin
  generalize ⌈proposals d⌉₊ = m
  induction m with
  | zero => exact finite_pure []
  | succ m ih =>
    apply finite_bind ih
    intro xs
    apply finite_map
    apply finite_bind (finite_idealIndex _)
    intro a
    split
    · exact finite_map (Set.toFinite _) _
    · exact finite_pure none

private theorem finite_idealMerge {n : ℕ} (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    (idealMerge d j xs ys).support.Finite := by
  unfold idealMerge
  dsimp only
  refine finite_foldl _ ?_ _ _ (finite_pure [])
  intro p ij hp
  split
  · exact finite_bind hp (fun _ => finite_map (Set.toFinite _) _)
  · exact hp

private theorem finite_idealBuild {n : ℕ} (d : GridData n) (k : ℕ) (c : Vec n) :
    (idealBuild d k c).support.Finite := by
  induction k generalizing c with
  | zero => exact finite_idealLeaf d c
  | succ k ih =>
    unfold idealBuild
    apply finite_bind (finite_map (finite_idealIndex _) _)
    intro a
    exact finite_bind (ih a) (fun xs => finite_bind (ih _) (finite_idealMerge d _ xs))

private theorem diff_reduce_mem {n : ℕ} (B : RationalBasis n) (v : Vec n) :
    v - reduceCoset B v ∈ lattice B := by
  refine ⟨fun i => ⌊(rationalInverse B).mulVec v i⌋, ?_⟩
  simp only [reduceCoset, sub_sub_cancel]

private theorem reduceCoset_sub_lattice {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (v w : Vec n) (hw : w ∈ lattice B) : reduceCoset B (v - w) = reduceCoset B v := by
  obtain ⟨a, rfl⟩ := (mem_lattice_iff B w).mp hw
  have hf (i : Fin n) : (⌊(rationalInverse B).mulVec (v - latticeMap B a) i⌋ : ℚ) =
      (⌊(rationalInverse B).mulVec v i⌋ : ℚ) - a i := by
    rw [Matrix.mulVec_sub, inverse_mul_latticeMap B hB, Pi.sub_apply,
      Int.floor_sub_intCast, Int.cast_sub]
  simp only [reduceCoset, hf]
  rw [← Pi.sub_def, Matrix.mulVec_sub, latticeMap_apply B a]
  abel

private theorem reduceCoset_eq_of_sub_mem {n : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    {v w : Vec n} (h : v - w ∈ lattice B) : reduceCoset B v = reduceCoset B w := by
  simpa only [sub_sub_cancel] using (reduceCoset_sub_lattice B hB v (v-w) h).symm

private theorem idealBuild_congr_coset {n : ℕ} (d : GridData n) (hB : d.gamma.basis.det ≠ 0)
    (k : ℕ) {v w : Vec n} (h : v - w ∈ lattice d.gamma.basis) :
    idealBuild d k v = idealBuild d k w := by
  have he (x : Vec n) :
      reduceCoset d.gamma.basis (x-v) = reduceCoset d.gamma.basis (x-w) := by
    apply reduceCoset_eq_of_sub_mem _ hB
    change (x-v)-(x-w) ∈ latticeSubgroup d.gamma.basis
    rw [show (x-v)-(x-w) = -(v-w) by abel]
    exact (latticeSubgroup d.gamma.basis).neg_mem h
  cases k <;> simp only [idealBuild, Model.idealLeaf, he]

private def gridPoint {n : ℕ} (δ : ℚ) (v : Vec n) : Grid.grid n δ :=
  if hv : v ∈ Grid.grid n δ then ⟨v, hv⟩ else 0

private theorem gridPoint_val {n : ℕ} {δ : ℚ} {v : Vec n} (hv : v ∈ Grid.grid n δ) :
    (gridPoint δ v).val = v := by simp [gridPoint, hv]

private theorem reduce_mem_grid {n : ℕ} {B : RationalBasis n} {δ : ℚ}
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) (v : Grid.grid n δ) :
    reduceCoset B v.val ∈ Grid.grid n δ := by
  have h := (Grid.grid n δ).sub_mem v.property (hgrid (diff_reduce_mem B v.val))
  simpa only [sub_sub_cancel] using h

private theorem reduce_class {n : ℕ} {B : RationalBasis n} {δ : ℚ}
    (hgrid : latticeSubgroup B ≤ Grid.grid n δ) (v : Grid.grid n δ) :
    Grid.classOf B δ (gridPoint δ (reduceCoset B v.val)) = Grid.classOf B δ v := by
  apply (Grid.classOf_eq_iff ..).mpr
  rw [gridPoint_val (reduce_mem_grid hgrid v), ← neg_sub]
  exact (latticeSubgroup B).neg_mem (diff_reduce_mem B v.val)

private theorem idealShift_grid {n : ℕ} (d : GridData n)
    (hgrid : latticeSubgroup d.gamma.basis ≤ Grid.grid n d.delta) {a : Vec n}
    (ha : a ∈ (idealShift d).support) : a ∈ Grid.grid n d.delta := by
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  exact reduce_mem_grid hgrid ⟨_, fun j => ⟨(digit (period d) i j.val : ℤ), by simp⟩⟩

private theorem shift_classes {n : ℕ} (d : GridData n) (hd : Admissible d)
    [Fintype (Grid.GridQuotient d.gamma.basis d.delta)] (hu : GridUniform) :
    (idealShift d).map (fun a => Grid.classOf d.gamma.basis d.delta (gridPoint d.delta a)) =
      Grid.uniformPMF (Grid.GridQuotient d.gamma.basis d.delta) := by
  apply PMF.ext
  intro a
  obtain ⟨v, rfl⟩ := Grid.classOf_surjective d.gamma.basis d.delta a
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    Grid.uniformPMF_apply, ← Nat.card_eq_fintype_card, ← hu n d hd v.val v.property]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor <;> intro hz <;> refine ⟨?_, hz.2⟩
  · have hclass := (Grid.classOf_eq_iff ..).mp (Set.mem_singleton_iff.mp hz.1)
    change z - v.val ∈ lattice d.gamma.basis
    simpa only [gridPoint_val (idealShift_grid d hd.2.2.2.1 hz.2)] using hclass
  · apply Set.mem_singleton_iff.mpr
    apply (Grid.classOf_eq_iff ..).mpr
    simpa only [gridPoint_val (idealShift_grid d hd.2.2.2.1 hz.2)] using
      (show z - v.val ∈ lattice d.gamma.basis from hz.1)

private theorem bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  apply PMF.ext
  intro b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp only [(p.apply_eq_zero_iff a).mpr ha, zero_mul]

private abbrev Coset {n : ℕ} (d : GridData n) := Grid.GridQuotient d.gamma.basis d.delta

private def representative {n : ℕ} (d : GridData n) (a : Coset d) : Grid.grid n d.delta :=
  (Grid.classOf_surjective d.gamma.basis d.delta a).choose

private theorem class_representative {n : ℕ} (d : GridData n) (a : Coset d) :
    Grid.classOf d.gamma.basis d.delta (representative d a) = a :=
  (Grid.classOf_surjective d.gamma.basis d.delta a).choose_spec

private def gridChildren {n : ℕ} (d : GridData n) (k : ℕ) (a : Coset d) :
    RandomList (Grid.grid n d.delta) :=
  (FiniteLaw.mk (idealBuild d k (representative d a).val) (finite_idealBuild d k _)).map
    (fun xs => OccurrenceList.ofList (xs.map (gridPoint d.delta)))

private theorem gridChildren_projected {n : ℕ} (d : GridData n) (k : ℕ) (a : Coset d)
    (hgrid : latticeSubgroup d.gamma.basis ≤ Grid.grid n d.delta)
    (ih : MomentsAt d k (representative d a).val) :
    (gridChildren d k a).pmf.map projected = idealBuild d k (representative d a).val := by
  let p := idealBuild d k (representative d a).val
  change (p.map _).map projected = p
  rw [PMF.map_comp]
  conv_rhs => rw [← PMF.map_id p]
  change p.bind _ = p.bind _
  apply bind_congr_support
  intro xs hx
  apply congrArg PMF.pure
  simp only [Function.comp_apply, id_eq, projected, OccurrenceList.toList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  apply List.map_congr_left
  intro x hx'
  apply gridPoint_val
  have hxg := hgrid (ih.1 xs hx x hx').2
  simpa only [sub_add_cancel] using (Grid.grid n d.delta).add_mem hxg (representative d a).property

private theorem idealBuild_grid_succ {n : ℕ} (d : GridData n) (hd : Admissible d)
    (hu : GridUniform) (k : ℕ) (c : Grid.grid n d.delta)
    (ih : ∀ x ∈ Grid.grid n d.delta, MomentsAt d k x) [Fintype (Coset d)]
    (p : ℝ≥0) (hp : p ≤ 1) (hcoin : idealCoin (q n) = (Merge.coin p hp).pmf) :
    let j := treeDepth n - (k+1)
    idealBuild d (k+1) c.val =
      (Search.InternalWork.gridSearchMergeLaw d.gamma.basis d.delta
        (rationalWidth n d.ell (j+1)) (rationalWidth n d.ell j)
        (Grid.classOf d.gamma.basis d.delta c) (gridChildren d k) p hp).pmf.map projected := by
  let B := d.gamma.basis
  let π := Grid.classOf B d.delta
  let hgrid := hd.2.2.2.1
  let hB := hd.2.2.1
  have child (x : Grid.grid n d.delta) (a : Coset d) (ha : π x = a) :
      (gridChildren d k a).pmf.map projected = idealBuild d k x.val := by
    rw [gridChildren_projected d k a hgrid (ih _ (representative d a).property)]
    apply idealBuild_congr_coset d hB
    apply (Grid.classOf_eq_iff ..).mp
    exact (class_representative d a).trans ha.symm
  dsimp only
  rw [idealBuild, Search.InternalWork.gridSearchMergeLaw]
  simp only [FiniteLaw.bind, FiniteLaw.prod]
  change _ = ((Grid.uniformPMF (Coset d)).bind _).map projected
  rw [← shift_classes d hd hu, PMF.map_bind, PMF.bind_map]
  apply bind_congr_support
  intro a ha
  let x := gridPoint d.delta a
  have hx : x.val = a := gridPoint_val (idealShift_grid d hgrid ha)
  let y := gridPoint d.delta (reduceCoset B (x-c).val)
  have hy : y.val = reduceCoset B (a-c.val) := by
    rw [show y.val = reduceCoset B (x-c).val from gridPoint_val (reduce_mem_grid hgrid (x-c))]
    change reduceCoset B (x.val-c.val) = _
    rw [hx]
  change (idealBuild d k a).bind (fun xs =>
    (idealBuild d k (reduceCoset B (a-c.val))).bind (fun ys => idealMerge d _ xs ys)) =
      PMF.map projected (((gridChildren d k (π x)).prod (gridChildren d k (π x - π c))).pmf.bind _)
  rw [← hx, ← child x (π x) rfl]
  have hy' : y.val = reduceCoset B (x.val-c.val) := by rw [hx, hy]
  rw [← hy', ← child y (π x - π c) ((reduce_class hgrid (x-c)).trans (map_sub π x c))]
  simp only [FiniteLaw.prod, FiniteLaw.bind, FiniteLaw.map, PMF.bind_map, PMF.map_bind,
    PMF.bind_bind]
  apply congrArg (gridChildren d k (π x)).pmf.bind
  funext L
  apply congrArg (gridChildren d k (π x - π c)).pmf.bind
  funext T
  exact idealMerge_grid d _ L T p hp hcoin

private theorem count_ofFn {α : Type*} [BEq α] [LawfulBEq α] (k : ℕ) (f : Fin k → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp only [beq_iff_eq]
    exact Nat.add_comm _ _

private theorem count_projected {n : ℕ} {δ : ℚ}
    (L : OccurrenceList (Grid.grid n δ)) (x : Grid.grid n δ) :
    (projected L).count x.val = L.count x := by
  rw [projected, List.count_map_of_injective _ _ Subtype.val_injective, OccurrenceList.toList,
    count_ofFn, OccurrenceList.count_eq_sum]

private theorem expect_nat {α β : Type*} (p : FiniteLaw α) (f : α → β) (g : β → ℕ) :
    (∑' b, (p.pmf.map f) b * (g b : ℝ≥0∞)) =
      ENNReal.ofReal (p.expect (fun a => (g (f a) : ℝ))) := by
  let r := p.map f
  change (∑' b, r.pmf b * (g b : ℝ≥0∞)) = _
  have he : r.expect (fun b => (g b : ℝ)) = p.expect (fun a => (g (f a) : ℝ)) :=
    FiniteLaw.expect_map p f _
  rw [← he, FiniteLaw.expect, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rw [tsum_eq_sum (s := r.support)]
  · apply Finset.sum_congr rfl
    intro b _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (r.pmf.apply_ne_top b),
      ENNReal.ofReal_natCast]
  · intro b hb
    simp only [r.pmf_eq_zero_of_not_mem hb, zero_mul]

private theorem first_projected {n : ℕ} {δ : ℚ} (p : RandomList (Grid.grid n δ))
    (x : Grid.grid n δ) :
    (∑' xs, (p.pmf.map projected) xs * (xs.count x.val : ℝ≥0∞)) =
      ENNReal.ofReal (firstMoment p x) := by
  rw [expect_nat, firstMoment]
  simp only [count_projected]

private theorem factorial_projected {n : ℕ} {δ : ℚ} (p : RandomList (Grid.grid n δ))
    (x y : Grid.grid n δ) :
    (∑' xs, (p.pmf.map projected) xs * (xs.count x.val : ℝ≥0∞) *
      ((xs.count y.val - if x.val = y.val then 1 else 0 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (factorialMoment p x y) := by
  simp_rw [mul_assoc, ← Nat.cast_mul]
  rw [expect_nat, factorialMoment]
  simp only [count_projected, OccurrenceList.pairCount_eq_nat_sub, Subtype.val_inj]
  by_cases h : x = y
  · simp only [h, ite_true, Nat.mul_sub_left_distrib, mul_one]
  · simp only [h, ite_false, Nat.sub_zero]

private theorem factor_one_le {n : ℕ} (d : GridData n) (k : ℕ) : 1 ≤ factorAt d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hθ := Analysis.theta_nonneg d.gamma.basis (radiusAt d k)
    have hE : 1 ≤ 1 + Analysis.theta d.gamma.basis (radiusAt d k) + (2:ℝ)^(n+1)/N n := by
      have hN : 0 ≤ (2:ℝ)^(n+1)/N n := by positivity
      linarith 
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ih) hE

private theorem radius_pos {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ) :
    0 < radiusAt d k := by
  have h : (0 : ℝ) < d.ell := by exact_mod_cast hd.1
  have hR := width_pos n (treeDepth n-k) h
  rw [← rationalWidth_eq] at hR
  exact_mod_cast hR

private theorem gridChildren_moments {n : ℕ} (d : GridData n) (hd : Admissible d)
    (k : ℕ) (ih : ∀ c ∈ Grid.grid n d.delta, MomentsAt d k c) (a : Coset d) :
    MomentBounds (gridChildren d k a) (Merge.childSet d.gamma.basis d.delta (radiusAt d k) a)
      (Merge.intensity n (N n) (covolume d.gamma.basis) (radiusAt d k)) (factorAt d k) := by
  let c := representative d a
  let p := gridChildren d k a
  let A := Merge.intensity n (N n) (covolume d.gamma.basis) (radiusAt d k)
  have hc := ih c.val c.property
  have hproj : p.pmf.map projected = idealBuild d k c.val :=
    gridChildren_projected d k a hd.2.2.2.1 hc
  have hA : 0 ≤ A := (Merge.intensity_pos n (by exact_mod_cast N_pos n)
    (covolume_pos hd.2.2.1) (by exact_mod_cast radius_pos d hd k)).le
  have valid (x : Grid.grid n d.delta) :
      x ∈ Merge.childSet d.gamma.basis d.delta (radiusAt d k) a ↔
        x.val ∈ cube (radiusAt d k) ∧ x.val - c.val ∈ lattice d.gamma.basis := by
    rw [Merge.mem_childSet _ hd.2.1, ← class_representative d a, Grid.classOf_eq_iff]
  refine ⟨?_, hA, factor_one_le d k, ?_, ?_⟩
  · intro L hL i
    apply (valid _).mpr
    have hxs : projected L ∈ (p.pmf.map projected).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨L, (FiniteLaw.mem_support ..).mp hL, rfl⟩
    rw [hproj] at hxs
    exact hc.1 _ hxs _ (List.mem_map.mpr ⟨L.value i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
  · intro x hx
    apply (ENNReal.ofReal_eq_ofReal_iff (firstMoment_nonneg p x) hA).mp
    rw [← first_projected, hproj]
    exact hc.2.1 _ ((valid x).mp hx)
  · intro x hx y hy
    have hK : 0 ≤ factorAt d k := zero_le_one.trans (factor_one_le d k)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (sq_nonneg A))).mp
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow hA, ← factorial_projected, hproj]
    exact hc.2.2 _ _ ((valid x).mp hx) ((valid y).mp hy)

private theorem radius_aligned {n : ℕ} (d : GridData n) (hd : Admissible d) (k : ℕ) :
    ∃ m : ℕ, radiusAt d k = m * d.delta := by
  obtain ⟨u, hu⟩ := hd.2.2.2.2.2.2.1 (treeDepth n-k) (Nat.sub_le ..)
  change radiusAt d k / (6 * d.delta) = u at hu
  have hR := radius_pos d hd k
  have hδ := hd.2.1
  have hu' : 0 ≤ u := by
    exact_mod_cast (show 0 ≤ (u : ℚ) by rw [← hu]; positivity)
  have hc : (u.toNat : ℚ) = u := by exact_mod_cast Int.toNat_of_nonneg hu'
  refine ⟨6 * u.toNat, ?_⟩
  rw [(div_eq_iff (by positivity : (6 * d.delta) ≠ 0)).mp hu, Nat.cast_mul, hc]
  ring

theorem mergeMoments_holds : Literature.BoxPeriodization → GridUniform → ∀ (n : ℕ) (d : GridData n), 1 ≤ n → Admissible d →
    ∀ k < treeDepth n, (∀ c ∈ Grid.grid n d.delta, MomentsAt d k c) →
      ∀ c ∈ Grid.grid n d.delta, MomentsAt d (k+1) c := by
  intro L6 hu n d _ hd k hk ih c hc
  let B := d.gamma.basis
  let δ := d.delta
  let j := treeDepth n-(k+1)
  let R := rationalWidth n d.ell (j+1)
  let S := rationalWidth n d.ell j
  let γ : ℚ := 19/20
  let g : Grid.grid n δ := ⟨c, hc⟩
  let C := Grid.classOf B δ g
  let hB := hd.2.2.1
  let hδ := hd.2.1
  let hgrid := hd.2.2.2.1
  let := Grid.finite_gridQuotient B hB δ hδ hgrid
  let := Fintype.ofFinite (Coset d)
  have hR : R = radiusAt d k := congrArg (rationalWidth n d.ell) (by (dsimp [j]; omega))
  have hS : γ * R = S := by
    simp only [γ, R, S, rationalWidth, pow_succ]
    ring
  have hRpos : 0 < R := hR.symm ▸ radius_pos d hd k
  have hγpos : 0 < γ := by norm_num [γ]
  have hγ : γ ≤ 1 := by norm_num [γ]
  have hSR : S ≤ R := by rw [← hS]; exact mul_le_of_le_one_left hRpos.le hγ
  have hSpos : 0 < S := hS ▸ mul_pos hγpos hRpos
  obtain ⟨m, halign⟩ := radius_aligned d hd k
  let p : ℝ≥0 := ⟨(q n : ℝ), by exact_mod_cast (q_pos n).le⟩
  have hp : p ≤ 1 := by
    change (q n : ℝ) ≤ (1 : ℝ)
    exact_mod_cast (q_lt_one n).le
  have hcoin : idealCoin (q n) = (Merge.coin p hp).pmf :=
    idealCoin_eq_coin (q_pos n).le (q_lt_one n).le
  have hp₀ : (p : ℝ) = Merge.retention n (N n) γ := by
    change (q n : ℝ) = _
    rw [q_real, Merge.retention]
    norm_num [Algorithm.gamma, γ]
  have hb (a : Coset d) :
      MomentBounds (gridChildren d k a) (Merge.childSet B δ R a)
        (Merge.intensity n (N n) (covolume B) R) (factorAt d k) := by
    rw [hR]
    exact gridChildren_moments d hd k ih a
  let search := Search.InternalWork.gridSearchMergeLaw B δ R S C (gridChildren d k) p hp
  let merged := Merge.gridMergeLaw B δ R S C (gridChildren d k) p hp
  let valid := Merge.childSet B δ S C
  let A := Merge.intensity n (N n) (covolume B) S
  have bounds : MomentBounds merged valid A (factorAt d (k+1)) := by
    rw [factorAt, ← hR]
    simpa only [hS, ← Rat.cast_mul] using
      Merge.gridMerge_paper_momentBounds L6 B hB hδ hgrid m (hR.trans halign) hRpos hγpos hγ
        (N n) (factorAt d k) (by exact_mod_cast N_pos n) C (gridChildren d k) hb p hp hp₀
  have hLaw : idealBuild d (k+1) c = search.pmf.map projected :=
    idealBuild_grid_succ d hd hu k g ih p hp hcoin
  have hObs {α : Type} (f : OccurrenceList (Grid.grid n δ) → α)
      (hf : ∀ U V, OccurrenceList.Renaming U V → f U = f V) :
      search.pmf.map f = merged.pmf.map f :=
    Search.InternalWork.gridSearchMergeLaw_observable_pmf_eq B hRpos.le hSpos.le hSR C
      (gridChildren d k) p hp f hf
  have hExpect (f : OccurrenceList (Grid.grid n δ) → ℝ)
      (hf : ∀ U V, OccurrenceList.Renaming U V → f U = f V) :
      search.expect f = merged.expect f := by
    simpa only [FiniteLaw.expect_map, Function.id_comp] using
      (FiniteLaw.expect_eq_of_pmf_eq (p := search.map f) (q := merged.map f) (hObs f hf) id)
  have membership (x : Grid.grid n δ) :
      x ∈ valid ↔ x.val ∈ cube (radiusAt d (k+1)) ∧ x.val-c ∈ lattice B := by
    rw [Merge.mem_childSet _ hδ, Grid.classOf_eq_iff]
    rfl
  have inject (x : Vec n) (hx : x-c ∈ lattice B) : x ∈ Grid.grid n δ := by
    simpa only [sub_add_cancel] using (Grid.grid n δ).add_mem (hgrid hx) hc
  simp only [MomentsAt]
  rw [hLaw]
  refine ⟨?_, ?_, ?_⟩
  · intro xs hxs x hx
    obtain ⟨L, hL, rfl⟩ := (PMF.mem_support_map_iff ..).mp hxs
    let test (U : OccurrenceList (Grid.grid n δ)) := decide (U.SupportedOn (valid : Set _))
    have ht : test L ∈ (search.pmf.map test).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨L, hL, rfl⟩
    rw [hObs test (fun _ _ h => by simp only [test, h.supportedOn_iff])] at ht
    obtain ⟨U, hU, hUL⟩ := (PMF.mem_support_map_iff ..).mp ht
    have hvalid := bounds.supported U ((FiniteLaw.mem_support ..).mpr hU)
    have hL' : L.SupportedOn (valid : Set _) := by
      apply of_decide_eq_true
      simpa only [test, hvalid, decide_true] using hUL.symm
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx'
    exact (membership _).mp (hL' i)
  · intro x hx
    let x' : Grid.grid n δ := ⟨x, inject x hx.2⟩
    change (∑' xs, (search.pmf.map projected) xs * (xs.count x'.val : ℝ≥0∞)) = ENNReal.ofReal A
    rw [first_projected, show firstMoment search x' = firstMoment merged x' from
      hExpect _ (fun _ _ h => congrArg (fun t : ℕ => (t : ℝ)) (h.count_eq x'))]
    exact congrArg ENNReal.ofReal (bounds.mean_eq x' ((membership x').mpr hx))
  · intro x y hx hy
    let x' : Grid.grid n δ := ⟨x, inject x hx.2⟩
    let y' : Grid.grid n δ := ⟨y, inject y hy.2⟩
    change (∑' xs, (search.pmf.map projected) xs * (xs.count x'.val : ℝ≥0∞) *
      ((xs.count y'.val - if x'.val = y'.val then 1 else 0 : ℕ) : ℝ≥0∞)) ≤
        ENNReal.ofReal (factorAt d (k+1)) * ENNReal.ofReal A ^ 2
    rw [factorial_projected, show factorialMoment search x' y' = factorialMoment merged x' y' from
      hExpect _ (fun _ _ h => congrArg (fun t : ℕ => (t : ℝ)) (h.pairCount_eq x' y')),
      ← ENNReal.ofReal_pow bounds.intensity_nonneg,
      ← ENNReal.ofReal_mul (zero_le_one.trans bounds.factor_one_le)]
    exact ENNReal.ofReal_le_ofReal
      (bounds.factorial_le x' ((membership x').mpr hx) y' ((membership y').mpr hy))

end LinftySVP.Layered.Main
