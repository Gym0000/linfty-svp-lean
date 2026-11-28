import LinftySVP.Layered.Proofs.C5.Voronoi
import LinftySVP.Layered.Proofs.C5.Scalar
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! ALNS20 v1 §2.3 and §3, Algorithm 2, exact block oracle and slack one.
Changes are always carried in coefficients of the incoming rectangular basis.
The oracle parameter in these reusable loops is closed twice in this module. -/

namespace LinftySVP.Layered.Main.C5
open FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open scoped BigOperators

def blockLength (d : ℕ) : ℕ := ⌈2 * (d : ℚ) / 3⌉₊
def half (d : ℕ) := (d+1)/2

def first {d k} (z : Coeff k) : Coeff d := fun i => if h : i.val < k then z ⟨_,h⟩ else 0

def tidy {m d} (B : Mat m d) (U : Change d) : Run (Change d) :=
  let A := (matrixView (applyChange B U)).read
  let V := (matrixView (combine U (sizeReductionChange A 0))).read
  arithmetic (width B + width A + width (intMatrixRat U) + width (intMatrixRat V)) V

/-- Fix the selected primitive head. LLL only touches the projected free
suffix. Full descending size reduction preserves the resulting GS vectors. -/
def install {m d} (B : Mat m d) (z : Coeff d) : Run (Change d) := do
  let U := (matrixView (completion z)).read
  let A := (matrixView (applyChange B U)).read
  let tail := (matrixView (block A 1 (d-1))).read
  let _ ← arithmetic (width B + zwidth z + width A + width tail + width (intMatrixRat U)) ()
  let V ← lll tail
  tidy B (combine U (embed 1 V))

def primal (o : Oracle) {m d} (B : Mat m d) : Run (Change d) := do
  let z ← query o B
  install B z

def dualMove (o : Oracle) {m d} (B : Mat m d) : Run (Change d) := do
  let D := (matrixView (reverseDual B)).read
  let _ ← arithmetic (width B + width D) ()
  let U ← primal o D
  let V := (matrixView (returnDual U)).read
  let C := (matrixView (applyChange B V)).read
  let _ ← arithmetic (width C + width (intMatrixRat U) + width (intMatrixRat V)) ()
  let W ← lll C
  tidy B (combine V W)

def moveAt (o : Oracle) {m d} (B : Mat m d) (U : Change d) (start len : ℕ)
    (dualBlock : Bool) : Run (Change d) := do
  let C := (matrixView (applyChange B U)).read
  let A := (matrixView (block C start len)).read
  let _ ← arithmetic (width B + width C + width A + width (intMatrixRat U)) ()
  let V ← if dualBlock then dualMove o A else primal o A
  tidy B (combine U (embed start V))

def primalSweep (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) : Run (Change d) := do
  let q := d-k
  let V ← moveAt o B U 0 q false
  let lastStart := max (k-1) q
  (List.range (lastStart-q+1)).foldlM (fun T j => moveAt o B T (q+j) (d-(q+j)) false) V

def tour (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) : Run (Bool × Change d) := do
  let q := d-k
  let P ← primalSweep o B k U
  let Q ← moveAt o B P 1 q true
  let X := (matrixView (applyChange B P)).read
  let Y := (matrixView (applyChange B Q)).read
  let _ ← arithmetic (width X + width Y) ()
  if 4 * gsAt X q < gsAt Y q then pure (true,Q) else pure (false,P)

def slideLoop (o : Oracle) {m d} (B : Mat m d) (k : ℕ) : ℕ → Change d → Run (Change d)
  | 0,U => paid 1 U
  | fuel+1,U => do
    let (changed,V) ← tour o B k U
    if changed then slideLoop o B k fuel V else pure V

def slide (o : Oracle) {m d} (B : Mat m d) (k : ℕ) : Run (Change d) := do
  let P := prefixVolume (denominator B) B (d-k)
  let _ ← arithmetic (width B + P.num.natAbs.size) ()
  slideLoop o B k (P.num.natAbs.size+1) 1

/-- The final exact query is on the first k columns. Return its coefficients
through the entire slide change, including zero extension into the suffix. -/
def shortVia (o : Oracle) {m d} (B : Mat m d) (k : ℕ) : Run (Coeff d) := do
  let U ← slide o B k
  let C := (matrixView (applyChange B U)).read
  let H := (matrixView (block C 0 k)).read
  let z ← query o H
  let _ ← arithmetic (width B + width C + width H + width (intMatrixRat U) + zwidth z) ()
  pure (U.mulVec (first z))

def ExactUpTo (o : Oracle) (k : ℕ) : Prop := ∀ {m r} (B : Mat m r), 0 < r → r ≤ k →
  FullColRank B → IsShortest B (position B (o B).out)

def HeadBound {m r} (B : Mat m r) (a : ℝ) : Prop := ∀ j : Fin r, j.val = 0 →
  FasterSVP.GDD26.norm (col B j) ≤ a * lambda1 B

/-- Only the SVP inequalities actually used in ALNS20 Thm. 3.2. -/
def SlideBounds {m d} (B : Mat m d) (k : ℕ) : Prop :=
  let q := d-k
  HeadBound (block B 0 q) 2 ∧
  (∀ i, q ≤ i → i ≤ max (k-1) q → HeadBound (block B i (d-i)) 2) ∧
  HeadBound (reverseDual (block B 1 q)) 2

noncomputable def factor (d k : ℕ) : ℝ :=
  let q := d-k
  2 * Real.sqrt (k : ℝ) * (4 * (q : ℝ)) ^
    (((q : ℝ)+1)/(q-1 : ℝ) * (q/(2*k)))

/-- MV13 Cor. 5.5, base oracle used at half rank. -/
theorem basic_exact (k : ℕ) : ExactUpTo basicMV k := by
  intro m r B hr _ h
  exact mapped_shortest B h hr _ (lll_unit B)

set_option backward.isDefEq.respectTransparency false

private theorem matRead {m d : ℕ} {α : Type} (A : Matrix (Fin m) (Fin d) α) :
    ((matrixView A).read : Matrix (Fin m) (Fin d) α) = A := matrixView_read A

private theorem embed_split {p t r : ℕ} (V : Change r) :
    embed (d := p+(r+t)) p V = suffixChange p
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks V 0 0 (1 : Change t))) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · simp [embed, suffixChange, Matrix.reindex_apply, Matrix.one_apply, Nat.not_le_of_gt a.isLt]
  · simp [embed, suffixChange, Matrix.reindex_apply, Nat.not_le_of_gt a.isLt, Fin.ext_iff]
    omega
  · simp [embed, suffixChange, Matrix.reindex_apply, Nat.not_le_of_gt b.isLt, Fin.ext_iff]
    omega
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) a <;>
      refine Fin.addCases (fun e => ?_) (fun e => ?_) b <;>
      simp only [suffixChange, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₁] <;>
      simp [embed, Matrix.one_apply, Fin.ext_iff, c.isLt, e.isLt,
        show ∀ (x : Fin r) (y : Fin t), x.val ≠ r+y.val by intros; omega,
        show ∀ (x : Fin r) (y : Fin t), r+y.val ≠ x.val by intros; omega]

private theorem embed_unit {d r : ℕ} (p : ℕ) (inside : p+r ≤ d) (V : Change r)
    (hv : IsUnit V.det) : IsUnit (embed (d := d) p V).det := by
  obtain ⟨t, rfl⟩ : ∃ t, d = p+(r+t) := ⟨d-(p+r),by omega⟩
  rw [embed_split]
  apply suffixChange_isUnit
  simpa only [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem combine_unit {d} {U V : Change d} (hu : IsUnit U.det) (hv : IsUnit V.det) :
    IsUnit (combine U V).det := by
  rw [combine, Matrix.det_mul]
  exact hu.mul hv

private theorem tidy_out {m d} (B : Mat m d) (U : Change d) :
    (tidy B U).out = combine U (sizeReductionChange (applyChange B U) 0) := by
  simp only [tidy, matRead, arithmetic]

private theorem tidy_unit {m d} (B : Mat m d) {U : Change d} (hu : IsUnit U.det) :
    IsUnit (tidy B U).out.det := by
  rw [tidy_out]
  exact combine_unit hu (sizeReductionChange_isUnit _ _)

private theorem install_out {m d} (B : Mat m d) (z : Coeff d) :
    (install B z).out = (tidy B (combine (completion z)
      (embed 1 (lll (block (applyChange B (completion z)) 1 (d-1))).out))).out := by
  simp only [install, Bind.bind, matRead]

private theorem completion_unit_all {d} (z : Coeff d) : IsUnit (completion z).det := by
  by_cases hd : 0 < d
  · by_cases hz : z = 0
    · subst z
      have fold_id {α : Type} (xs : List α) (v : ℤ × Change d) :
          xs.foldl (fun w _ => w) v = v := by
        induction xs with
        | nil => rfl
        | cons a xs ih => exact ih
      unfold completion
      split <;> rename_i hcase
      case isFalse => contradiction
      simp only [Pi.zero_apply, or_true, ↓reduceIte, fold_id,
        lt_irrefl, Int.natAbs_zero]
      convert (isUnit_one : IsUnit (1 : ℤ)) using 1
      have e : (fun i j : Fin d => if i = ⟨0,hd⟩ ∧ j = ⟨0,hd⟩ then (1 : ℤ)
          else if i = j then 1 else 0) = (1 : Change d) := by
        ext i j
        simp only [Matrix.one_apply]
        split <;> simp_all
      rw [e, Matrix.det_one]
    · exact (completion_spec z hz hd).1
  · simp [completion, hd]

private theorem install_unit_all {m d} (B : Mat m d) (z : Coeff d) :
    IsUnit (install B z).out.det := by
  by_cases hd : 0 < d
  · rw [install_out]
    exact tidy_unit _ (combine_unit (completion_unit_all z) (embed_unit 1 (by omega) _ (lll_unit _)))
  · have ed : d = 0 := by omega
    subst d
    simp

private theorem head_combination {d} (hd : 0 < d) (U V : Change d)
    (hv : ∀ i, V i ⟨0,hd⟩ = (1 : Change d) i ⟨0,hd⟩) (i : Fin d) :
    combine U V i ⟨0,hd⟩ = U i ⟨0,hd⟩ := by
  simp only [combine, Matrix.mul_apply, hv, Matrix.one_apply]
  simp

private theorem primal_unit_all (o : Oracle) {m d} (B : Mat m d) :
    IsUnit (primal o B).out.det := install_unit_all B (o B).out

private theorem return_unit_all {d} (V : Change d) (hv : IsUnit V.det) :
    IsUnit (returnDual V).det :=
  (returnDual_spec (1 : Mat d d) (Matrix.linearIndependent_cols_of_det_ne_zero (A := (1 : Mat d d)) (by rw [Matrix.det_one]; exact one_ne_zero)) V hv).1

private theorem dualMove_unit_all (o : Oracle) {m d} (B : Mat m d) :
    IsUnit (dualMove o B).out.det := by
  simp only [dualMove, Bind.bind, matRead]
  exact tidy_unit _ (combine_unit (return_unit_all _ (primal_unit_all _ _)) (lll_unit _))

private theorem moveAt_unit (o : Oracle) {m d} (B : Mat m d) (U : Change d)
    (hu : IsUnit U.det) {p r} (inside : p+r ≤ d) (b : Bool) :
    IsUnit (moveAt o B U p r b).out.det := by
  cases b <;> simp only [moveAt, Bool.false_eq_true, ↓reduceIte, Bind.bind, matRead] <;>
    apply tidy_unit <;> apply combine_unit hu <;> apply embed_unit p inside
  · exact primal_unit_all _ _
  · exact dualMove_unit_all _ _

private theorem fold_out_invariant {α β : Type} (xs : List α) (f : β → α → Run β)
    (P : β → Prop) (step : ∀ x ∈ xs, ∀ u, P u → P (f u x).out) (u : β) (hu : P u) :
    P (xs.foldlM f u).out := by
  induction xs generalizing u with
  | nil => exact hu
  | cons a xs ih =>
    exact ih (fun x hx => step x (List.mem_cons_of_mem a hx)) _ (step a (by simp) _ hu)

private theorem primalSweep_unit (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (hk : k ≤ d)
    (U : Change d) (hu : IsUnit U.det) : IsUnit (primalSweep o B k U).out.det := by
  simp only [primalSweep, Bind.bind]
  apply fold_out_invariant _ _ (fun V : Change d => IsUnit V.det)
  · intro j hj V hv
    have hj' := List.mem_range.mp hj
    apply moveAt_unit _ _ _ hv (by omega)
  · exact moveAt_unit _ _ _ hu (by omega) false

/-- ALNS20 §2.3 / GDD26 App. A.4, first column and unimodularity. -/
theorem install_head {m d} (B : Mat m d) (h : FullColRank B) (hd : 0 < d)
    (z : Coeff d) (hz : z ≠ 0) : IsUnit (install B z).out.det ∧
    ∀ i, (install B z).out i ⟨0,hd⟩ = primitiveCoeffs z i := by
  refine ⟨install_unit_all B z, ?_⟩
  intro i
  rw [install_out, tidy_out, head_combination hd, head_combination hd]
  · exact (completion_spec z hz hd).2 i
  · intro j
    simp [embed, Matrix.one_apply]
  · intro j
    simp only [sizeReductionChange, Matrix.sub_apply, Matrix.of_apply, sub_eq_self]
    exact suffixCorrections_supported _ _ ⟨0,hd⟩ j (Nat.zero_le _)

private def intervalCols {m d} (B : Mat m d) (p r : ℕ) (bound : p+r ≤ d) : Mat m r :=
  fun i j => B i ⟨p+j.val, by have := j.isLt; omega⟩

private def leading {m d} (B : Mat m d) (p : ℕ) (bound : p ≤ d) : Mat m p :=
  fun i j => B i (j.castLE bound)

private theorem leading_rank {m d} (B : Mat m d) (h : FullColRank B) (p : ℕ) (bound : p ≤ d) :
    FullColRank (leading B p bound) :=
  h.comp (Fin.castLE bound) (by intro x y e; exact Fin.ext (congrArg (fun i : Fin d => i.val) e))

private theorem block_projection {m d} (B : Mat m d) (h : FullColRank B)
    (p r : ℕ) (bound : p+r ≤ d) :
    block B p r = A4.orthogonalProjection (leading B p (by omega)) * intervalCols B p r bound := by
  ext i j
  have hj : p+j.val < d := by have := j.isLt; omega
  let a : Fin d := ⟨p,by omega⟩
  let b : Fin d := ⟨p+j.val,hj⟩
  change _ = (A4.orthogonalProjection (prefixMatrix B a)).mulVec (col B b) i
  rw [← (congrFun (residual_eq_projection B a (prefixMatrix_fullColRank B h a) (col B b)) i)]
  have cut : Finset.Iio a = Finset.univ.filter (fun t : Fin d => t.val < p) := by
    ext t
    simp [a,Fin.lt_def]
  simp only [block, tabulate_eq, dite_eq_left hj, Preprocessing.residual, Pi.sub_apply,
    Finset.sum_apply, cut, Finset.sum_filter, a, b, col, ite_apply, Pi.zero_apply]

private theorem block_zero {m d} (B : Mat m d) {r : ℕ} (bound : r ≤ d) :
    block B 0 r = leading B r bound := by
  ext i j
  simp [block,leading,Nat.lt_of_lt_of_le j.isLt bound,col]
  rfl

private theorem block_split_rank {m p r t} (B : Mat m (p+(r+t))) (h : FullColRank B) :
    FullColRank (block B p r) := by
  let F := leading B p (by omega)
  let A := intervalCols B p r (by omega)
  have hf := leading_rank B h p (by omega)
  rw [block_projection B h p r (by omega)]
  apply Matrix.mulVec_injective_iff.mp
  intro x y eqxy
  change (A4.orthogonalProjection F * A).mulVec x = (A4.orthogonalProjection F * A).mulVec y at eqxy
  let z := x-y
  have hz : (A4.orthogonalProjection F).mulVec (A.mulVec z) = 0 := by
    rw [Matrix.mulVec_mulVec, show z=x-y from rfl, Matrix.mulVec_sub, eqxy, sub_self]
  obtain ⟨c,hc⟩ := (A4.orthogonalProjection_mulVec_eq_zero_iff F hf _).mp hz
  let w : Fin (p+(r+t)) → ℚ := Fin.addCases (-c) (Fin.addCases z 0)
  have hw : B.mulVec w = 0 := by
    funext i
    change ∑ j, B i j * w j = 0
    rw [Fin.sum_univ_add]
    simp only [w,Fin.addCases_left,Fin.addCases_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,add_zero,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    change -(F.mulVec c i) + A.mulVec z i = 0
    rw [hc, neg_add_cancel]
  have hw0 := (Matrix.mulVec_injective_iff.mpr h) (hw.trans (Matrix.mulVec_zero B).symm)
  apply sub_eq_zero.mp
  funext j
  simpa only [w,Fin.addCases_right,Fin.addCases_left,Pi.zero_apply] using congrFun hw0 ((j.castAdd t).natAdd p)

private theorem position_first {m d k} (B : Mat m d) (bound : k ≤ d) (z : Coeff k) :
    position B (first z) = position (block B 0 k) z := by
  rw [block_zero B bound]
  obtain ⟨t,rfl⟩ : ∃ t, d=k+t := ⟨d-k,by omega⟩
  funext i
  simp [position,Matrix.mulVec,dotProduct,Fin.sum_univ_add,first,leading]
  rfl

private theorem position_combine {m d} (B : Mat m d) (U : Change d) (v : Coeff d) :
    position B (U.mulVec v) = position (applyChange B U) v := by
  simp only [position,applyChange_eq,← Matrix.mulVec_mulVec,intMatrixRat_mulVec]

/-- ALNS20 §2.1, projection preserves the rank of each in-bounds interval. -/
theorem block_rank {m d} (B : Mat m d) (h : FullColRank B) (start len : ℕ)
    (inside : start+len ≤ d) : FullColRank (block B start len) := by
  obtain ⟨t,rfl⟩ : ∃ t, d=start+(len+t) := ⟨d-(start+len),by omega⟩
  exact block_split_rank B h

private theorem first_block_col {m d p r} (B : Mat m d) (bound : p+r ≤ d) (hr : 0 < r) :
    col (block B p r) ⟨0,hr⟩ = rationalGS B ⟨p,by omega⟩ := by
  let j : Fin d := ⟨p,by omega⟩
  have e : rationalGS B j = Preprocessing.residual B j (col B j) := by
    apply toE_injective
    rw [rationalGS_spec, toE_residual, gs, InnerProductSpace.gramSchmidt_def]
    simp only [Submodule.starProjection_singleton]
    rfl
  change _ = rationalGS B j
  rw [e]
  have cut : Finset.Iio j = Finset.univ.filter (fun a : Fin d => a.val < p) := by
    ext a
    simp [j,Fin.lt_def]
  funext i
  simp [block, col,Preprocessing.residual, j, show p < d by omega, cut, Finset.sum_filter, ite_apply]

open scoped MatrixOrder in
private theorem gram_positive {m r} (B : Mat m r) (h : FullColRank B) :
    0 < (B.transpose * B).det := by
  have pos : (B.transpose * B).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self B
  exact (pos.posDef_iff_det_ne_zero.mpr (A4.gram_isUnit B h).ne_zero).det_pos

private abbrev gramDet {m d} (B : Mat m d) : ℚ := (B.transpose * B).det

/-- The Schur complement of the leading Gram matrix is the Gram matrix of the projected block. -/
private theorem gram_split {m d} (B : Mat m d) (h : FullColRank B) {p r}
    (bound : p+r ≤ d) :
    gramDet (leading B (p+r) bound) =
      gramDet (leading B p (by omega)) * gramDet (block B p r) := by
  let F := leading B p (by omega)
  let A := intervalCols B p r bound
  let H := leading B (p+r) bound
  let P := A4.orthogonalProjection F
  have hf := leading_rank B h p (by omega)
  have cols : H.submatrix id finSumFinEquiv = Matrix.fromCols F A := by
    ext i j
    cases j <;> rfl
  have g : gramDet H = ((Matrix.fromCols F A).transpose * Matrix.fromCols F A).det := by
    rw [gramDet,← cols, ← Matrix.det_submatrix_equiv_self finSumFinEquiv (H.transpose*H)]
    rfl
  have symm : P.transpose = P := by
    simp only [P,A4.orthogonalProjection,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_mul,Matrix.transpose_nonsing_inv,Matrix.transpose_transpose,Matrix.mul_assoc]
  have proj : (P*A).transpose*(P*A) = A.transpose*A -
      (A.transpose*F)*(F.transpose*F)⁻¹*(F.transpose*A) := by
    rw [Matrix.transpose_mul,symm,← Matrix.mul_assoc,Matrix.mul_assoc A.transpose P P,
      A4.orthogonalProjection_idempotent _ hf]
    simp only [A4.orthogonalProjection,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.mul_assoc]
    rfl
  let := Matrix.invertibleOfIsUnitDet (F.transpose*F) (A4.gram_isUnit _ hf)
  change gramDet H = gramDet F * gramDet _
  rw [g,Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv,block_projection B h p r bound]
  exact congrArg (fun T : Mat r r => gramDet F * T.det) proj.symm

private theorem gram_step {m d} (B : Mat m d) (h : FullColRank B) (p : ℕ) (bound : p < d) :
    gramDet (leading B (p+1) bound) =
      gramDet (leading B p bound.le) * gsSq B ⟨p,bound⟩ := by
  rw [gram_split B h bound]
  congr 1
  rw [gramDet,Matrix.det_fin_one]
  let C := block B p 1
  change (col C 0 ⬝ᵥ col C 0) = _
  have ec : col C 0 = rationalGS B ⟨p,bound⟩ := first_block_col B (p := p) (r := 1) (by omega) (by decide)
  rw [ec]
  simp [gsSq,normSq,dotProduct,pow_two]

private theorem prefix_gram {m d} (B : Mat m d) (h : FullColRank B)
    (D p : ℕ) (bound : p ≤ d) :
    prefixVolume D B p = (D : ℚ)^(2*p) * gramDet (leading B p bound) := by
  induction p with
  | zero => simp [prefixVolume,gramDet]
  | succ p ih =>
    have hp : p < d := by omega
    have inc : prefixVolume D B (p+1) = prefixVolume D B p *
        ((D : ℚ)^2 * gsSq B ⟨p,hp⟩) := by
      let f (j : Fin d) := (D : ℚ)^2 * gsSq B j
      have point (j : Fin d) : (if j.val < p+1 then f j else 1) =
          (if j.val < p then f j else 1) * (if j = ⟨p,hp⟩ then f ⟨p,hp⟩ else 1) := by
        by_cases e : j = ⟨p,hp⟩
        · subst j; simp
        · have ne : j.val ≠ p := fun he => e (Fin.ext he)
          by_cases lt : j.val < p <;> simp [e,lt,show (j.val<p+1) ↔ j.val<p by omega]
      simp only [prefixVolume, ← show ∀ j, f j = (D : ℚ)^2 * gsSq B j from fun _ => rfl,
        point,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [inc,ih hp.le,gram_step B h p hp, Nat.mul_add, pow_add]
    ring

private theorem clear_integral {m d} (B : Mat m d) :
    ∃ Z : Matrix (Fin m) (Fin d) ℤ, (denominator B : ℚ) • B = intMatrixRat Z := by
  have dv (i : Fin m) (j : Fin d) : (B i j).den ∣ denominator B :=
    (Finset.dvd_prod_of_mem (fun t => (B i t).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ t, (B s t).den) (Finset.mem_univ i))
  choose u hu using dv
  refine ⟨fun i j => (u i j : ℤ) * (B i j).num, ?_⟩
  ext i j
  change (denominator B : ℚ) * B i j = ((↑(u i j) * (B i j).num : ℤ) : ℚ)
  rw [hu i j]
  push_cast
  have en := (div_eq_iff (by exact_mod_cast (B i j).den_ne_zero)).mp (Rat.num_div_den (B i j))
  linear_combination -(u i j : ℚ)*en

private theorem prefix_cleared_integer {m d} (B : Mat m d) (h : FullColRank B)
    (D p : ℕ) (hp : p ≤ d) (hd : 0 < D)
    (integral : ∃ Z : Matrix (Fin m) (Fin d) ℤ, (D : ℚ) • B = intMatrixRat Z) :
    ∃ n : ℕ, 0 < n ∧ prefixVolume D B p = n := by
  obtain ⟨Z,hZ⟩ := integral
  let H := leading B p hp
  let T := Z.submatrix id (Fin.castLE hp)
  have eq : (D : ℚ) • H = intMatrixRat T := by
    ext i j
    exact congrFun (congrFun hZ i) (j.castLE hp)
  have detEq : prefixVolume D B p = ((T.transpose*T).det : ℤ) := by
    rw [prefix_gram B h D p hp]
    have e := congrArg (fun A : Mat m p => (A.transpose*A).det) eq
    change (((D : ℚ) • H).transpose * ((D : ℚ) • H)).det =
      ((intMatrixRat T).transpose * intMatrixRat T).det at e
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.det_smul,Fintype.card_fin,← sq] at e
    rw [pow_mul]
    refine e.trans ?_
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [intMatrixRat,Matrix.mul_apply]
  have pos : 0 < prefixVolume D B p := by
    rw [prefix_gram B h D p hp]
    exact mul_pos (pow_pos (by exact_mod_cast hd) _) (gram_positive _ (leading_rank B h _ hp))
  have zi : 0 < (T.transpose*T).det := by exact_mod_cast detEq ▸ pos
  refine ⟨(T.transpose*T).det.toNat,by omega,?_⟩
  exact detEq.trans (by exact_mod_cast (Int.toNat_of_nonneg zi.le).symm)

private theorem denominator_positive {m d} (B : Mat m d) : 0 < denominator B :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

private theorem change_combine {m d} (B : Mat m d) (U V : Change d) :
    applyChange B (combine U V) = applyChange (applyChange B U) V := by
  simp only [applyChange,combine,intMatrixRat,Matrix.map_mul,Matrix.mul_assoc]

private theorem gram_change {m d} (B : Mat m d) (U : Change d) (hu : IsUnit U.det) :
    gramDet (applyChange B U) = gramDet B := by
  simp only [gramDet,applyChange,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B.transpose B,← Matrix.mul_assoc,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose]
  have det := (Int.castRingHom ℚ).map_det U
  change (U.det : ℚ) = (intMatrixRat U).det at det
  rw [← det]
  rcases Int.isUnit_iff.mp hu with e | e <;> simp [e]

/-- The first n columns generate the same integer lattice, witnessed by an integral basis change. -/
private def Keeps {m d} (B C : Mat m d) (n : ℕ) (hn : n ≤ d) : Prop :=
  ∃ V : Change n, IsUnit V.det ∧ leading C n hn = applyChange (leading B n hn) V

private theorem keeps_trans {m d n} {B C H : Mat m d} {hn : n ≤ d}
    (bc : Keeps B C n hn) (ch : Keeps C H n hn) : Keeps B H n hn := by
  obtain ⟨U,hu,eqU⟩ := bc
  obtain ⟨V,hv,eqV⟩ := ch
  exact ⟨combine U V,combine_unit hu hv,by rw [change_combine,← eqU,eqV]⟩

private theorem keeps_gram {m d n} {B C : Mat m d} {hn : n ≤ d} (rel : Keeps B C n hn) :
    gramDet (leading C n hn) = gramDet (leading B n hn) := by
  obtain ⟨U,hu,e⟩ := rel
  rw [e,gram_change _ U hu]

private def topChange {d n} (U : Change d) (hn : n ≤ d) : Change n :=
  U.submatrix (Fin.castLE hn) (Fin.castLE hn)

private theorem top_factor {m d n} (B : Mat m d) (U : Change d) (hn : n ≤ d)
    (hz : ∀ i j : Fin d, n ≤ i.val → j.val < n → U i j = 0) :
    leading (applyChange B U) n hn = applyChange (leading B n hn) (topChange U hn) := by
  obtain ⟨t,rfl⟩ : ∃ t, d=n+t := ⟨d-n,by omega⟩
  ext i j
  simp only [leading,applyChange,Matrix.mul_apply,Fin.sum_univ_add,intMatrixRat,Matrix.map_apply,
    topChange,Matrix.submatrix_apply]
  have kill (u : Fin t) : U (u.natAdd n) (j.castLE hn) = 0 :=
    hz _ _ (by simp) j.isLt
  simp only [kill,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

private theorem embed_keeps {m d p r n} (B : Mat m d) (V : Change r) (hv : IsUnit V.det)
    (hn : n ≤ d) (outside : n ≤ p ∨ p+r ≤ n) :
    Keeps B (applyChange B (embed p V)) n hn := by
  let E : Change d := embed p V
  have noCross : ∀ i j : Fin d, n ≤ i.val → j.val < n → E i j = 0 := by
    intro i j hi hj
    have neq : i ≠ j := by intro e; subst j; omega
    have cut : ¬(p ≤ i.val ∧ i.val-p < r ∧ p ≤ j.val ∧ j.val-p < r) := by omega
    simp [E,embed,cut,neq]
  refine ⟨topChange E hn,?_,top_factor B E hn noCross⟩
  rcases outside with left | right
  · have e : topChange E hn = 1 := by
      ext i j
      have no : ¬p ≤ i.val := by have := i.isLt; omega
      simp [E,topChange,embed,Matrix.one_apply,Fin.ext_iff,no]
    rw [e,Matrix.det_one]
    exact isUnit_one
  · have e : topChange E hn = embed (d := n) p V := by
      ext i j
      simp [E,topChange,embed,Fin.ext_iff]
    exact e ▸ embed_unit p right V hv

private theorem tidy_keeps {m d} (B : Mat m d) (U : Change d) (n : ℕ) (hn : n ≤ d) :
    Keeps (applyChange B U) (applyChange B (tidy B U).out) n hn := by
  rw [tidy_out,change_combine]
  let A := applyChange B U
  let R := sizeReductionChange A 0
  have lower (i j : Fin d) (lt : j < i) : R i j = 0 := by
    simp [R,sizeReductionChange,lt.ne',suffixCorrections_supported A 0 j i lt.le]
  have diag (j : Fin d) : R j j = 1 := by
    simp [R,sizeReductionChange,suffixCorrections_supported A 0 j j le_rfl]
  refine ⟨topChange R hn,?_,top_factor A R hn (fun i j hi hj => lower i j (by
    change j.val < i.val; omega))⟩
  rw [Matrix.det_of_isUpperTriangular (show (topChange R hn).IsUpperTriangular from
    fun i j lt => lower _ _ lt)]
  simp [topChange,diag]

private theorem moveAt_out (o : Oracle) {m d} (B : Mat m d) (U : Change d) (p r : ℕ) (b : Bool) :
    let A := block (applyChange B U) p r
    (moveAt o B U p r b).out =
      (tidy B (combine U (embed p ((if b then dualMove o A else primal o A).out)))).out := by
  cases b <;> simp only [moveAt,Bind.bind,matRead,Bool.false_eq_true,↓reduceIte]

private theorem move_keeps (o : Oracle) {m d} (B : Mat m d) (U : Change d) (p r : ℕ)
    (b : Bool) (n : ℕ) (hn : n ≤ d) (outside : n ≤ p ∨ p+r ≤ n) :
    Keeps (applyChange B U) (applyChange B (moveAt o B U p r b).out) n hn := by
  rw [moveAt_out]
  apply keeps_trans _ (tidy_keeps _ _ _ hn)
  rw [change_combine]
  apply embed_keeps _ _ _ hn outside
  cases b
  · exact primal_unit_all _ _
  · exact dualMove_unit_all _ _

private theorem sweep_keeps (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) :
    Keeps (applyChange B U) (applyChange B (primalSweep o B k U).out) (d-k) (Nat.sub_le ..) := by
  simp only [primalSweep,Bind.bind]
  apply fold_out_invariant _ _ (fun V : Change d =>
    Keeps (applyChange B U) (applyChange B V) (d-k) (Nat.sub_le ..))
  · intro j _ V hv
    exact keeps_trans hv (move_keeps o B V _ _ false _ _ (Or.inl (by omega)))
  · exact move_keeps o B U 0 _ false _ _ (Or.inr (by omega))

private theorem clear_change {m d} (B : Mat m d) (U : Change d) :
    ∃ Z : Matrix (Fin m) (Fin d) ℤ, (denominator B : ℚ) • applyChange B U = intMatrixRat Z := by
  obtain ⟨A,hA⟩ := clear_integral B
  refine ⟨A*U,?_⟩
  rw [applyChange,← Matrix.smul_mul,hA]
  simp only [intMatrixRat,Matrix.map_mul]

private theorem tour_result (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) :
    let P := (primalSweep o B k U).out
    let Q := (moveAt o B P 1 (d-k) true).out
    (tour o B k U).out =
      if 4 * gsAt (applyChange B P) (d-k) < gsAt (applyChange B Q) (d-k)
      then (true,Q) else (false,P) := by
  dsimp only
  simp only [tour,Bind.bind,matRead,Pure.pure,paid]
  split <;> rfl

private theorem gs_positive {m d} (B : Mat m d) (h : FullColRank B) (j : Fin d) :
    0 < gsSq B j := by
  have e := gram_positive _ (leading_rank B h (j.val+1) j.isLt)
  change 0 < gramDet _ at e
  rw [gram_step B h j.val j.isLt] at e
  exact pos_of_mul_pos_right e (gram_positive _ (leading_rank B h j.val j.isLt.le)).le

private theorem leading_block {m d p r n} (B : Mat m d) (hn : n ≤ r) :
    leading (block B p r) n hn = block B p n := by
  ext i j
  simp only [leading,block,tabulate_eq]
  rfl

private theorem block_gs {m d p r} (B : Mat m d) (h : FullColRank B)
    (bound : p+r ≤ d) (j : Fin r) :
    gsSq (block B p r) j = gsSq B ⟨p+j.val,by have := j.isLt; omega⟩ := by
  have inside : p+j.val < d := by have := j.isLt; omega
  have loc := gram_step (block B p r) (block_rank B h p r bound) j.val j.isLt
  rw [leading_block,leading_block] at loc
  have whole := gram_step B h (p+j.val) inside
  have reassoc : gramDet (leading B (p+j.val+1) inside) =
      gramDet (leading B (p+(j.val+1)) (by omega)) := by congr 1
  rw [reassoc,gram_split B h (p := p) (r := j.val+1) (by omega),
    gram_split B h (p := p) (r := j.val) (by omega),loc] at whole
  rw [← mul_assoc] at whole
  exact mul_left_cancel₀ (mul_ne_zero (gram_positive _ (leading_rank B h p (by omega))).ne'
    (gram_positive _ (block_rank B h p j.val (by omega))).ne') whole

private theorem dualGram {m r} (A : Mat m r) (h : FullColRank A) :
    (dual A).transpose * dual A = (A.transpose*A)⁻¹ := by
  rw [dual_formula A h,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ A.transpose A,Matrix.nonsing_inv_mul _ (A4.gram_isUnit A h),Matrix.one_mul]

private theorem revGram {m r} (A : Mat m r) (h : FullColRank A) :
    (reverseDual A).transpose * reverseDual A =
      ((A.transpose*A)⁻¹).submatrix Fin.rev Fin.rev := by
  rw [← dualGram A h]
  simp only [reverseDual,tabulate_eq]
  rfl

private theorem rev_gramDet {m r} (A : Mat m r) (h : FullColRank A) :
    gramDet (reverseDual A) = (gramDet A)⁻¹ := by
  unfold gramDet
  rw [revGram A h,show (Fin.rev : Fin r → Fin r) = Fin.revPerm from rfl,
    Matrix.det_submatrix_equiv_self,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]

private theorem rev_rank {m r} (A : Mat m r) (h : FullColRank A) : FullColRank (reverseDual A) := by
  let T := reverseDual A
  have ne : (T.transpose*T).det ≠ 0 := by
    change gramDet (reverseDual A) ≠ 0
    rw [rev_gramDet A h]
    exact inv_ne_zero (A4.gram_isUnit A h).ne_zero
  apply Matrix.mulVec_injective_iff.mp
  intro x y eq
  change T.mulVec x = T.mulVec y at eq
  apply Matrix.mulVec_injective_of_det_ne_zero ne
  simp only [← Matrix.mulVec_mulVec,eq]

/-- The last diagonal cofactor of the inverse Gram matrix gives the squared length of the first reversed-dual column. -/
private theorem rev_head_sq {m r} (B : Mat m (r+1)) (h : FullColRank B) :
    normSq (col (reverseDual B) 0) = (gsSq B (Fin.last r))⁻¹ := by
  let G := B.transpose*B
  let H := leading B r (Nat.le_succ _)
  have detEq : G.det = gramDet H * gsSq B (Fin.last r) := gram_step B h r (by omega)
  have e := congrFun (congrFun (revGram B h) 0) 0
  have diag : normSq (col (reverseDual B) 0) = G⁻¹ (Fin.last r) (Fin.last r) := by
    simpa only [normSq,pow_two,Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Fin.rev_zero,col,G] using e
  have minor : G.submatrix Fin.castSucc Fin.castSucc = H.transpose*H := rfl
  rw [diag,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,minor,
    show (-1 : ℚ) ^ ((Fin.last r).val + (Fin.last r).val) = 1 by simp [pow_add,← mul_pow],
    one_mul,detEq,mul_inv_rev]
  rw [mul_assoc,inv_mul_cancel₀ (gram_positive H (leading_rank B h r (by omega))).ne',mul_one]

private theorem rev_head_at {m r} (B : Mat m r) (h : FullColRank B) (hr : 0 < r) :
    normSq (col (reverseDual B) ⟨0,hr⟩) = (gsAt B (r-1))⁻¹ := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  simp only [Nat.add_sub_cancel,gsAt,dite_eq_left (Nat.lt_succ_self t)]
  exact rev_head_sq B h

private theorem gs_block_last {m d p r} (B : Mat m d) (h : FullColRank B)
    (bound : p+r ≤ d) (hr : 0 < r) :
    gsAt (block B p r) (r-1) = gsAt B (p+r-1) := by
  rw [gsAt,dite_eq_left (by omega),block_gs B h bound,gsAt,dite_eq_left (by omega)]
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem sqrt_gs {m d} (B : Mat m d) (h : FullColRank B) {i : ℕ} (hi : i < d) :
    0 < Real.sqrt (gsAt B i : ℝ) := by
  apply Real.sqrt_pos.mpr
  rw [gsAt,dite_eq_left hi]
  exact_mod_cast gs_positive B h ⟨_,hi⟩

private theorem rev_head_norm {m r} (B : Mat m r) (h : FullColRank B) (hr : 0 < r) :
    FasterSVP.GDD26.norm (col (reverseDual B) ⟨0,hr⟩) = (Real.sqrt (gsAt B (r-1) : ℝ))⁻¹ := by
  simp only [FasterSVP.GDD26.norm,rev_head_at B h hr,Rat.cast_inv, Real.sqrt_inv]

/-- ALNS20 Thm. 3.3. In the original common denominator the potential is a
positive integer and a committed dual pass reduces it by a factor of four. -/
theorem accepted_drop (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k)
    (U : Change d) (hu : IsUnit U.det) (hit : (tour o B k U).out.1 = true) :
    let D := denominator B
    let V := (tour o B k U).out.2
    ∃ a b : ℕ, 0 < b ∧ prefixVolume D (applyChange B U) (d-k) = a ∧
      prefixVolume D (applyChange B V) (d-k) = b ∧ 4*b ≤ a := by
  let q := d-k
  let P := (primalSweep o B k U).out
  let Q := (moveAt o B P 1 q true).out
  let X := applyChange B P
  let Y := applyChange B Q
  have bq : q < d := by dsimp [q]; omega
  have up := primalSweep_unit o B k (by omega) U hu
  have uq := moveAt_unit o B P up (p := 1) (r := q) (by dsimp [q]; omega) true
  have hx : FullColRank X := fullColRank_mul_intMatrix B h P up
  have hy : FullColRank Y := fullColRank_mul_intMatrix B h Q uq
  have tr := tour_result o B k U
  change (tour o B k U).out = (if 4*gsAt X q < gsAt Y q then (true,Q) else (false,P)) at tr
  by_cases inc : 4*gsAt X q < gsAt Y q
  · rw [ite_eq_left inc] at tr
    have same := keeps_gram (move_keeps o B P 1 q true (q+1) bq (Or.inr (by omega)))
    change gramDet (leading Y (q+1) bq) = gramDet (leading X (q+1) bq) at same
    rw [gram_step Y hy q bq,gram_step X hx q bq] at same
    simp only [gsAt,dite_eq_left bq] at inc
    have xp := gram_positive (leading X q bq.le) (leading_rank X hx q bq.le)
    have yp := gram_positive (leading Y q bq.le) (leading_rank Y hy q bq.le)
    have sp : 0 < gsSq X ⟨q,bq⟩ := by
      have next := gram_positive (leading X (q+1) bq) (leading_rank X hx _ bq)
      change 0 < gramDet _ at next
      rw [gram_step X hx q bq] at next
      exact pos_of_mul_pos_right next xp.le
    have drop : 4*gramDet (leading Y q bq.le) ≤ gramDet (leading X q bq.le) := by
      apply le_of_mul_le_mul_right _ sp
      have lt := mul_lt_mul_of_pos_left inc yp
      change _ < gramDet (leading Y q bq.le) * gsSq Y ⟨q,bq⟩ at lt
      rw [same] at lt
      linarith only [lt]
    obtain ⟨a,_,ha⟩ := prefix_cleared_integer (applyChange B U)
      (fullColRank_mul_intMatrix B h U hu) _ q bq.le (denominator_positive B) (clear_change B U)
    obtain ⟨b,hb,he⟩ := prefix_cleared_integer Y hy _ q bq.le (denominator_positive B) (clear_change B Q)
    refine ⟨a,b,hb,ha,?_,?_⟩
    · rw [tr]; exact he
    · have init := keeps_gram (sweep_keeps o B k U)
      change gramDet (leading X q _) = gramDet (leading (applyChange B U) q _) at init
      rw [prefix_gram (applyChange B U) (fullColRank_mul_intMatrix B h U hu) _ q bq.le,← init] at ha
      rw [prefix_gram Y hy _ q bq.le] at he
      have e := mul_le_mul_of_nonneg_left drop (by positivity : 0 ≤ (denominator B : ℚ)^(2*q))
      have result : (4:ℚ)*b ≤ a := by rw [← ha,← he]; linarith only [e]
      exact_mod_cast result
  · rw [ite_eq_right inc] at tr
    rw [tr] at hit
    contradiction

private theorem embed_columns {m d p r} (B : Mat m d) (V : Change r) (bound : p+r ≤ d) :
    let C := applyChange B (embed p V)
    leading C p (by omega) = leading B p (by omega) ∧
    intervalCols C p r bound = applyChange (intervalCols B p r bound) V := by
  obtain ⟨t,rfl⟩ : ∃ t, d=p+(r+t) := ⟨d-(p+r),by omega⟩
  constructor
  · ext i j
    change (applyChange B (embed p V)) i (j.castAdd (r+t)) = B i (j.castAdd (r+t))
    rw [embed_split]
    simp [applyChange,suffixChange,intMatrixRat,Matrix.mul_apply,Fin.sum_univ_add,
      Matrix.reindex_apply,Matrix.one_apply]
  · ext i j
    change (applyChange B (embed p V)) i ((j.castAdd t).natAdd p) = _
    rw [embed_split]
    simp [applyChange,suffixChange,intMatrixRat,Matrix.mul_apply,Fin.sum_univ_add,
      Matrix.reindex_apply,intervalCols]
    rfl

private theorem block_embed {m d p r} (B : Mat m d) (h : FullColRank B) (V : Change r)
    (hv : IsUnit V.det) (bound : p+r ≤ d) :
    block (applyChange B (embed p V)) p r = applyChange (block B p r) V := by
  have hc := fullColRank_mul_intMatrix B h _ (embed_unit p bound V hv)
  have e := embed_columns B V bound
  rw [block_projection (applyChange B (embed p V)) hc _ _ bound, e.1,e.2,block_projection B h _ _ bound]
  exact (Matrix.mul_assoc ..).symm

private theorem keeps_projector {m d p} {B C : Mat m d} {hp : p ≤ d} (rel : Keeps B C p hp) :
    A4.orthogonalProjection (leading C p hp) = A4.orthogonalProjection (leading B p hp) := by
  obtain ⟨V,hv,eq⟩ := rel
  let F := leading B p hp
  let T := intMatrixRat V
  have ht : IsUnit T.det := by
    have e : (V.det : ℚ) = T.det := (Int.castRingHom ℚ).map_det V
    rw [← e]
    exact hv.map (Int.castRingHom ℚ)
  rw [eq]
  change 1 - (F*T) * ((F*T).transpose*(F*T))⁻¹ * (F*T).transpose =
    1 - F*(F.transpose*F)⁻¹*F.transpose
  rw [Matrix.transpose_mul,← Matrix.mul_assoc _ F T,Matrix.mul_assoc T.transpose F.transpose F,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ ht,
    Matrix.nonsing_inv_mul_cancel_left _ _ (T.isUnit_det_transpose ht)]

private theorem block_lattice {m d p r} (B : Mat m d) (h : FullColRank B) (bound : p+r ≤ d) :
    FasterSVP.GDD26.lattice (block B p r) =
      (A4.orthogonalProjection (leading B p (by omega))).mulVec ''
        FasterSVP.GDD26.lattice (leading B (p+r) bound) := by
  let F := leading B p (by omega)
  let A := intervalCols B p r bound
  let H := leading B (p+r) bound
  let P := A4.orthogonalProjection F
  have hf : FullColRank F := leading_rank B h p (by omega)
  have image (z : Coeff (p+r)) : P.mulVec (position H z) =
      position (block B p r) (fun j => z (j.natAdd p)) := by
    have split : position H z = position F (fun i => z (i.castAdd r)) +
        position A (fun j => z (j.natAdd p)) := by
      funext i
      exact Fin.sum_univ_add _
    rw [split,Matrix.mulVec_add,block_projection B h p r bound]
    simp only [P,position,Matrix.mulVec_mulVec,A4.orthogonalProjection_mul_prefix F hf,
      Matrix.zero_mulVec,zero_add]
    rfl
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    let w : Coeff (p+r) := Fin.addCases 0 z
    refine ⟨position H w,⟨w,rfl⟩,?_⟩
    exact (image w).trans (by simp only [w,Fin.addCases_right]; rfl)
  · rintro ⟨x,⟨w,rfl⟩,rfl⟩
    exact ⟨_,(image w).symm⟩

private theorem keeps_lambda {m d p r} {B C : Mat m d} (hb : FullColRank B) (hc : FullColRank C)
    (bound : p+r ≤ d) (l : Keeps B C p (by omega)) (u : Keeps B C (p+r) bound) :
    lambda1 (block C p r) = lambda1 (block B p r) := by
  obtain ⟨V,hv,ev⟩ := u
  have e : FasterSVP.GDD26.lattice (block C p r) = FasterSVP.GDD26.lattice (block B p r) := by
    rw [block_lattice C hc bound,block_lattice B hb bound,keeps_projector l,ev,
      show FasterSVP.GDD26.lattice (applyChange (leading B (p+r) bound) V) = _ from
        sameLattice_mul_intMatrix _ V hv]
  simp only [lambda1,e]

private theorem keeps_gs {m d i} {B C : Mat m d} (hb : FullColRank B) (hc : FullColRank C)
    (hi : i < d) (l : Keeps B C i hi.le) (u : Keeps B C (i+1) hi) :
    gsAt C i = gsAt B i := by
  have eq := keeps_gram u
  rw [gram_step B hb i hi,gram_step C hc i hi,keeps_gram l] at eq
  simp only [gsAt,dite_eq_left hi]
  exact mul_left_cancel₀ (gram_positive _ (leading_rank B hb i hi.le)).ne' eq

private theorem head_iff {m d p r} (B : Mat m d) (bound : p+r ≤ d) (hr : 0 < r) (a : ℝ) :
    HeadBound (block B p r) a ↔ Real.sqrt (gsAt B p : ℝ) ≤ a * lambda1 (block B p r) := by
  have eq : FasterSVP.GDD26.norm (col (block B p r) ⟨0,hr⟩) = Real.sqrt (gsAt B p : ℝ) := by
    rw [first_block_col B bound hr,gsAt,dite_eq_left (by omega)]
    rfl
  exact ⟨fun h => eq ▸ h _ rfl,fun h j hj => by rw [show j = ⟨0,hr⟩ from Fin.ext hj,eq]; exact h⟩

private theorem keep_head {m d p r} {B C : Mat m d} (hb : FullColRank B) (hc : FullColRank C)
    (bound : p+r ≤ d) (hr : 0 < r) (l : Keeps B C p (by omega)) (s : Keeps B C (p+1) (by omega))
    (u : Keeps B C (p+r) bound) {a : ℝ} (hd : HeadBound (block B p r) a) :
    HeadBound (block C p r) a := by
  rw [head_iff C bound hr,keeps_gs hb hc (by omega) l s,keeps_lambda hb hc bound l u]
  exact (head_iff B bound hr a).mp hd

private theorem primal_head (o : Oracle) {m r k} (A : Mat m r) (h : FullColRank A)
    (hr : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) :
    FasterSVP.GDD26.norm (col (applyChange A (primal o A).out) ⟨0,hr⟩) ≤ lambda1 A := by
  let z := (o A).out
  have shortest := ex A hr rk h
  have nz : z ≠ 0 := by
    intro eq
    apply shortest.2.1
    change position A z = 0
    rw [eq]
    exact Matrix.mulVec_zero A
  change FasterSVP.GDD26.norm (col (A*intMatrixRat (install A z).out) ⟨0,hr⟩) ≤ _
  rw [col_mul_intMatrix]
  simp_rw [(install_head A h hr z nz).2]
  exact (norm_primitiveCoeffs_le A z nz).trans (isShortest_norm_eq_lambda1 shortest).le

private theorem move_primal_head (o : Oracle) {m d k} (B : Mat m d) (h : FullColRank B)
    (U : Change d) (hu : IsUnit U.det) {p r} (bound : p+r ≤ d) (hr : 0 < r)
    (rk : r ≤ k) (ex : ExactUpTo o k) :
    HeadBound (block (applyChange B (moveAt o B U p r false).out) p r) 2 := by
  let C := applyChange B U
  let A := block C p r
  let V := (primal o A).out
  let W := combine U (embed p V)
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have ha := block_rank C hc p r bound
  have hv := primal_unit_all o A
  have hw : IsUnit W.det := combine_unit hu (embed_unit p bound V hv)
  have pre : block (applyChange B W) p r = applyChange A V := by
    rw [show W = combine U (embed p V) from rfl,change_combine]
    exact block_embed C hc V hv bound
  have left : HeadBound (block (applyChange B W) p r) 2 := by
    rw [pre]
    intro j hj
    rw [show j=⟨0,hr⟩ from Fin.ext hj]
    have e : lambda1 (applyChange A V) = lambda1 A := by
      simp only [lambda1,show FasterSVP.GDD26.lattice (applyChange A V) = _ from
        sameLattice_mul_intMatrix A V hv]
    rw [e]
    exact (primal_head o A ha hr rk ex).trans (by linarith [lambda1_nonneg A])
  rw [moveAt_out]
  exact keep_head (fullColRank_mul_intMatrix B h W hw)
    (fullColRank_mul_intMatrix B h _ (tidy_unit B hw)) bound hr
    (tidy_keeps B W p _) (tidy_keeps B W (p+1) _) (tidy_keeps B W (p+r) _) left

private theorem fold_out_eq {α β : Type} (xs : List α) (f : β → α → Run β) (u : β) :
    (xs.foldlM f u).out = xs.foldl (fun v j => (f v j).out) u := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem sweep_heads (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (U : Change d)
    (hu : IsUnit U.det) :
    let q := d-k
    let P := applyChange B (primalSweep o B k U).out
    HeadBound (block P 0 q) 2 ∧
      ∀ i, q ≤ i → i ≤ max (k-1) q → HeadBound (block P i (d-i)) 2 := by
  let q := d-k
  let limit := max (k-1) q
  have qk : q ≤ k := hk
  have q2 : 2 ≤ q := hq
  have qd : q < d := by dsimp [q]; omega
  have kd : k ≤ d := by omega
  have last : limit < d := by dsimp [limit]; omega
  let step := fun (V : Change d) (j : ℕ) => (moveAt o B V (q+j) (d-(q+j)) false).out
  let S := fun n => (List.range n).foldl step (moveAt o B U 0 q false).out
  have ns (n : ℕ) : S (n+1) = step (S n) n := by simp [S,List.range_succ]
  have inv (n : ℕ) (cap : n ≤ limit-q+1) :
      IsUnit (S n).det ∧ HeadBound (block (applyChange B (S n)) 0 q) 2 ∧
      ∀ j < n, HeadBound (block (applyChange B (S n)) (q+j) (d-(q+j))) 2 := by
    induction n with
    | zero =>
      exact ⟨moveAt_unit _ B U hu (by omega) false,
        move_primal_head o B h U hu (by omega) (by omega) qk ex,fun _ hj => by omega⟩
    | succ n ih =>
      obtain ⟨un,head,prev⟩ := ih (by omega)
      have active : q+n < d := by omega
      have room : q+n+(d-(q+n)) ≤ d := by omega
      have unit := moveAt_unit o B (S n) un room false
      let X := applyChange B (S n)
      let Y := applyChange B (step (S n) n)
      have hx : FullColRank X := fullColRank_mul_intMatrix B h _ un
      have hy : FullColRank Y := fullColRank_mul_intMatrix B h _ unit
      have keep (i : ℕ) (hi : i ≤ d) (out : i ≤ q+n ∨ q+n+(d-(q+n)) ≤ i) :
          Keeps X Y i hi := move_keeps o B (S n) _ _ false _ hi out
      have rk : d-(q+n) ≤ k := by change d-((d-k)+n) ≤ k; omega
      have current : HeadBound (block Y (q+n) (d-(q+n))) 2 :=
        move_primal_head o B h (S n) un room (by omega) rk ex
      rw [ns]
      refine ⟨unit,keep_head hx hy (by omega) (by omega) (keep _ _ (Or.inl (by omega)))
        (keep _ _ (Or.inl (by omega))) (keep _ _ (Or.inl (by omega))) head,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt | rfl
      · have old := prev j lt
        exact keep_head hx hy (by omega) (by omega) (keep _ _ (Or.inl (by omega)))
          (keep _ _ (Or.inl (by omega))) (keep _ _ (Or.inr (by omega))) old
      · exact current
  have tot := inv (limit-q+1) le_rfl
  have entry : (primalSweep o B k U).out = S (limit-q+1) := by
    simp only [primalSweep,Bind.bind,fold_out_eq,S,step,q,limit]
  simp only [entry]
  refine ⟨tot.2.1,?_⟩
  intro i lo hi
  have e : q+(i-q) = i := by dsimp [q]; omega
  have bh := tot.2.2 (i-q) (by change i-q < max (k-1) q-q+1; omega)
  rwa [e] at bh

private theorem lll_last_at {m r} (C : Mat m r) (h : FullColRank C) (hr : 0 < r) :
    gsAt C (r-1) ≤ gsAt (applyChange C (lll C).out) (r-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
  simp only [Nat.add_sub_cancel,gsAt,dite_eq_left (Nat.lt_succ_self n)]
  exact lll_last_monotone C h

/-- Installing the reversed-dual answer fixes its head. The following primal LLL pass can only increase the last GS height. -/
private theorem dualMove_bound (o : Oracle) {m r k} (A : Mat m r) (ha : FullColRank A)
    (hr : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) :
    (Real.sqrt (gsAt (applyChange A (dualMove o A).out) (r-1) : ℝ))⁻¹ ≤ lambda1 (reverseDual A) := by
  let D := reverseDual A
  let U := (primal o D).out
  let V := returnDual U
  let C := applyChange A V
  let W := (lll C).out
  let T := combine V W
  obtain ⟨v,eq⟩ := returnDual_spec A ha U (primal_unit_all o D)
  have hc : FullColRank C := fullColRank_mul_intMatrix A ha V v
  have wt : IsUnit T.det := combine_unit v (lll_unit C)
  have ht : FullColRank (applyChange A T) := fullColRank_mul_intMatrix A ha T wt
  have done : (dualMove o A).out = (tidy A T).out := by
    simp only [dualMove,Bind.bind,matRead,T,V,U,D,C,W]
  have keep := keeps_gs ht (fullColRank_mul_intMatrix A ha _ (tidy_unit A wt)) (by omega : r-1 < r)
    (tidy_keeps A T _ _) (tidy_keeps A T _ _)
  change gsAt (applyChange A (tidy A T).out) (r-1) = gsAt (applyChange A T) (r-1) at keep
  rw [done,keep,show T = combine V W from rfl,change_combine]
  have low := primal_head o D (rev_rank A ha) hr rk ex
  change FasterSVP.GDD26.norm (col (applyChange D U) ⟨0,hr⟩) ≤ _ at low
  change reverseDual C = applyChange D U at eq
  rw [← eq,rev_head_norm C hc hr] at low
  apply le_trans _ low
  apply inv_anti₀ (sqrt_gs C hc (by omega))
  exact Real.sqrt_le_sqrt (by exact_mod_cast lll_last_at C hc hr)

private theorem dual_candidate (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (P : Change d) (hp : IsUnit P.det) (q k : ℕ) (bound : 1+q ≤ d)
    (hq : 0 < q) (qk : q ≤ k) (ex : ExactUpTo o k) :
    (Real.sqrt (gsAt (applyChange B (moveAt o B P 1 q true).out) q : ℝ))⁻¹ ≤
      lambda1 (reverseDual (block (applyChange B P) 1 q)) := by
  let C := applyChange B P
  let A := block C 1 q
  let V := (dualMove o A).out
  let T := combine P (embed 1 V)
  let X := applyChange B T
  have hc : FullColRank C := fullColRank_mul_intMatrix B h P hp
  have uv := dualMove_unit_all o A
  have ut : IsUnit T.det := combine_unit hp (embed_unit 1 bound V uv)
  have hx : FullColRank X := fullColRank_mul_intMatrix B h T ut
  have pre : block X 1 q = applyChange A V := by
    dsimp only [X,T]
    rw [change_combine]
    exact block_embed C hc V uv bound
  have e := dualMove_bound o A (block_rank C hc 1 q bound) hq qk ex
  change (Real.sqrt (gsAt (applyChange A V) (q-1) : ℝ))⁻¹ ≤ _ at e
  rw [← pre,gs_block_last X hx bound hq,show 1+q-1=q by omega] at e
  have gs := keeps_gs hx (fullColRank_mul_intMatrix B h _ (tidy_unit B ut)) (by omega : q < d)
    (tidy_keeps B T q _) (tidy_keeps B T (q+1) _)
  rw [moveAt_out]
  exact gs.symm ▸ e

/-- ALNS20 Alg. 2, lines 2–9. A rejected dual candidate implies the
factor-two dual inequality on the returned *primal* basis. -/
theorem stopped_bounds (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k)
    (U : Change d) (hu : IsUnit U.det) (hit : (tour o B k U).out.1 = false) :
    SlideBounds (applyChange B (tour o B k U).out.2) k := by
  let q := d-k
  let P := (primalSweep o B k U).out
  let X := applyChange B P
  let Q := (moveAt o B P 1 q true).out
  let Y := applyChange B Q
  have q2 : 2 ≤ q := hq
  have qk : q ≤ k := hk
  have qd : q < d := by dsimp [q]; omega
  have pu := primalSweep_unit o B k (by omega) U hu
  have hx : FullColRank X := fullColRank_mul_intMatrix B h P pu
  have tr := tour_result o B k U
  change (tour o B k U).out = (if 4*gsAt X q < gsAt Y q then (true,Q) else (false,P)) at tr
  by_cases inc : 4*gsAt X q < gsAt Y q
  · rw [ite_eq_left inc] at tr
    rw [tr] at hit
    contradiction
  · rw [ite_eq_right inc] at tr
    rw [tr]
    have heads := sweep_heads o B h k hq hk ex U hu
    refine ⟨heads.1,heads.2,?_⟩
    have candidate := dual_candidate o B h P pu q k (by omega) (by omega) qk ex
    let a := Real.sqrt (gsAt X q : ℝ)
    let b := Real.sqrt (gsAt Y q : ℝ)
    have aa : 0 < a := sqrt_gs X hx qd
    have qu := moveAt_unit o B P pu (p := 1) (r := q) (by omega) true
    have bb : 0 < b := sqrt_gs Y (fullColRank_mul_intMatrix B h Q qu) qd
    have ba : b ≤ 2*a := by
      have e : (gsAt Y q : ℝ) ≤ 4*(gsAt X q : ℝ) := by exact_mod_cast le_of_not_gt inc
      simpa only [a,b,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] using
        (Real.sqrt_le_sqrt e)
    intro j hj
    rw [show j=⟨0,by omega⟩ from Fin.ext hj,rev_head_norm _ (block_rank X hx 1 q (by omega)) (by omega),
      gs_block_last X hx (p := 1) (r := q) (by omega) (by omega),show 1+q-1=q by omega]
    change a⁻¹ ≤ 2 * lambda1 (reverseDual (block X 1 q))
    change b⁻¹ ≤ lambda1 (reverseDual (block X 1 q)) at candidate
    apply le_trans _ (mul_le_mul_of_nonneg_left candidate (by norm_num : (0:ℝ) ≤ 2))
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ aa bb).mpr (by simpa using ba)

/-- ALNS20 Thm. 3.3, fixed cleared Gram minor at entry. -/
theorem prefix_integer {m d} (B : Mat m d) (h : FullColRank B) (q : ℕ) (hq : q ≤ d) :
    ∃ p : ℕ, 0 < p ∧ prefixVolume (denominator B) B q = p := by
  exact prefix_cleared_integer B h _ q hq (denominator_positive B) (clear_integral B)

/-- ALNS20 Alg. 2, both arms commit an integer unit (including the rejected candidate arm). -/
theorem tour_unit (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k)
    (U : Change d) (hu : IsUnit U.det) : IsUnit (tour o B k U).out.2.det := by
  have hp := primalSweep_unit o B k (by omega) U hu
  have hd := moveAt_unit o B _ hp (p := 1) (r := d-k) (by omega) true
  rw [tour_result]
  split <;> assumption

/-- ALNS20 Thm. 3.3, finite descent for precisely the fuel and tour used in slide. -/
theorem slide_stopped (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    IsUnit (slide o B k).out.det ∧ ∃ U : Change d, IsUnit U.det ∧
      (tour o B k U).out = (false,(slide o B k).out) := by
  let D := denominator B
  have loop : ∀ fuel U (p : ℕ), IsUnit U.det → 0 < p →
      prefixVolume D (applyChange B U) (d-k) = p → p < 2^fuel →
      IsUnit (slideLoop o B k fuel U).out.det ∧ ∃ W : Change d, IsUnit W.det ∧
        (tour o B k W).out = (false,(slideLoop o B k fuel U).out) := by
    intro fuel
    induction fuel with
    | zero => intro U p hu pos vol cap; simp at cap; omega
    | succ fuel ih =>
      intro U p hu pos vol cap
      cases ret : (tour o B k U).out with
      | mk take V =>
        have uv := tour_unit o B h k hq hk ex U hu
        rw [ret] at uv
        cases take with
        | false =>
          have done : (slideLoop o B k (fuel+1) U).out = V := by
            simp [slideLoop,Bind.bind,ret,Pure.pure,paid]
          rw [done]
          exact ⟨uv,U,hu,ret⟩
        | true =>
          obtain ⟨a,b,hb,ha,hbvol,lt⟩ := accepted_drop o B h k hq hk ex U hu (congrArg Prod.fst ret)
          have eqp : a = p := by exact_mod_cast ha.symm.trans vol
          rw [ret] at hbvol
          have cont : (slideLoop o B k (fuel+1) U).out = (slideLoop o B k fuel V).out := by
            simp [slideLoop,Bind.bind,ret]
          rw [cont]
          apply ih V b uv hb hbvol
          rw [pow_succ] at cap
          omega
  obtain ⟨p,pos,vol⟩ := prefix_integer B h (d-k) (Nat.sub_le ..)
  have ei : applyChange B (1 : Change d) = B := by simp [intMatrixRat]
  have bits : (prefixVolume D B (d-k)).num.natAbs = p := by
    change (prefixVolume (denominator B) B (d-k)).num.natAbs = p
    rw [vol]
    simp
  apply loop _ 1 p (by simp) pos (ei.symm ▸ vol)
  change p < 2^((prefixVolume D B (d-k)).num.natAbs.size+1)
  rw [bits,pow_succ]
  have := Nat.lt_size_self p
  omega

/-- ALNS20 Thm. 3.2, the two alternatives in its proof (rational GS heights). -/
def ShortTail {m d} (B : Mat m d) (k : ℕ) : Prop := ∀ i, d-k ≤ i → i ≤ max (k-1) (d-k) →
  Real.sqrt (gsAt B i : ℝ) ≤ 2*lambda1 B

private theorem lambda_le_member {m d} (B : Mat m d) {v : Point m}
    (hv : v ∈ FasterSVP.GDD26.lattice B) (nv : v ≠ 0) : lambda1 B ≤ FasterSVP.GDD26.norm v := by
  unfold lambda1
  refine csInf_le ?_ ⟨v,hv,nv,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨w,_,_,rfl⟩
  exact Real.sqrt_nonneg _

/-- Minkowski applied to a closed cube in real coordinates of the intrinsic rank. -/
private theorem cube_point {r : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin r) ℝ)
    (hm : IsUnit M.det) :
    ∃ z : Coeff r, z ≠ 0 ∧ ∀ i,
      |M.mulVec (fun j => (z j : ℝ)) i| ≤ |M.det| ^ (1/(r : ℝ)) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let e := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin r)) M hm
  let b := (Pi.basisFun ℝ (Fin r)).map e
  have hb (j i : Fin r) : b j i = M i j := by
    change (Matrix.toLin (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r)) M
      ((Pi.basisFun ℝ (Fin r)) j)) i = _
    rw [Matrix.toLin_eq_toLin',Matrix.toLin'_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
    rfl
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |M.det| := by
    rw [ZSpan.volume_fundamentalDomain, show Matrix.of b = M.transpose from Matrix.ext hb,
      Matrix.det_transpose]
  let c := |M.det| ^ (1/(r : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (abs_pos.mpr hm.ne_zero) _
  have hcPow : c^r = |M.det| := by
    simpa only [c,one_div] using Real.rpow_inv_natCast_pow (abs_nonneg M.det) hr.ne'
  let cube : Set (Fin r → ℝ) := Set.Icc (fun _ => -c) (fun _ => c)
  have vol : MeasureTheory.volume cube = ENNReal.ofReal |M.det| * 2^r := by
    dsimp [cube]
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_pow,← ENNReal.ofReal_pow hc.le,hcPow]
    simp [mul_comm]
  have symm : ∀ x ∈ cube, -x ∈ cube := by
    intro x hx
    exact ⟨fun i => neg_le_neg (hx.2 i),fun i => by simpa using neg_le_neg (hx.1 i)⟩
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x,nx,hx⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b MeasureTheory.volume) symm (convex_Icc _ _) isCompact_Icc
    (by rw [Module.finrank_pi,Fintype.card_fin,hvol,vol])
  choose z hz using (b.mem_span_iff_repr_mem ℤ (x : Fin r → ℝ)).mp x.property
  have repr : M.mulVec (fun j => (z j : ℝ)) = (x : Fin r → ℝ) := by
    funext i
    have eq := congrFun (b.sum_repr (x : Fin r → ℝ)) i
    simpa only [Finset.sum_apply,Pi.smul_apply, smul_eq_mul,hb, ← hz,algebraMap_int_eq,
      Int.coe_castRingHom,mul_comm,Matrix.mulVec,dotProduct] using eq
  refine ⟨z,?_,fun i => ?_⟩
  · intro ez
    apply nx
    apply Subtype.ext
    rw [← repr,ez]
    simp only [Pi.zero_apply, Int.cast_zero]
    exact Matrix.mulVec_zero M
  · rw [repr]
    exact abs_le.mpr ⟨hx.1 i,hx.2 i⟩

open scoped MatrixOrder in
/-- ALNS20 §2.1, the weak Hermite bound in the *intrinsic span* of a
rectangular rational basis. It also applies to each primal and dual twin block. -/
theorem intrinsic_hermite {m r} (B : Mat m r) (h : FullColRank B) (hr : 0 < r) :
    lambda1 B ≤ Real.sqrt r * latDet B ^ (1/(r : ℝ)) := by
  classical
  let A := B.map (Rat.castHom ℝ)
  have gram : A.transpose * A = (B.transpose * B).map (Rat.castHom ℝ) := by
    ext i j
    simp [A,Matrix.mul_apply]
  have pos : (A.transpose * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨M,eqM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  have eqG : A.transpose * A = M.transpose * M := by simpa [Matrix.star_eq_conjTranspose] using eqM
  have detG : ((B.transpose*B).det : ℝ) = M.det^2 := by
    have eq := congrArg Matrix.det (gram.symm.trans eqG)
    calc
      _ = ((B.transpose*B).map (Rat.castHom ℝ)).det := (Rat.castHom ℝ).map_det _
      _ = M.det^2 := by rw [eq,Matrix.det_mul,Matrix.det_transpose,pow_two]
  have posG : 0 < ((B.transpose*B).det : ℝ) := by exact_mod_cast gram_positive B h
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (by intro e; rw [detG,e] at posG; norm_num at posG)
  have vol : latDet B = |M.det| := by rw [latDet, detG,Real.sqrt_sq_eq_abs]
  obtain ⟨z,nz,small⟩ := cube_point hr M hm
  let v := position B z
  let w : Fin r → ℝ := fun j => (z j : ℝ)
  have nzero : v ≠ 0 := by
    intro zero
    have ez := (Matrix.mulVec_injective_iff.mpr h) (zero.trans (Matrix.mulVec_zero B).symm)
    apply nz
    funext j
    have hj := congrFun ez j
    change (z j : ℚ) = 0 at hj
    exact_mod_cast hj
  have length : ((normSq v : ℚ) : ℝ) = ∑ i, (M.mulVec w i)^2 := by
    have castv : (fun i => (v i : ℝ)) = A.mulVec w := by
      funext i
      simp [v,position,A,w,Matrix.mulVec,dotProduct]
    have inner {s : ℕ} (N : Matrix (Fin s) (Fin r) ℝ) :
        (N.mulVec w) ⬝ᵥ (N.mulVec w) = w ⬝ᵥ ((N.transpose*N).mulVec w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w, Matrix.vecMul_transpose]
    rw [show ((normSq v : ℚ):ℝ) = (A.mulVec w) ⬝ᵥ (A.mulVec w) by
      rw [← castv]; simp [normSq,dotProduct,pow_two],inner,eqG,← inner]
    simp [dotProduct,pow_two]
  let c := |M.det| ^ (1/(r:ℝ))
  have hc : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have sumle : (∑ i, (M.mulVec w i)^2) ≤ (r:ℝ)*c^2 := by
    calc
      _ ≤ ∑ _i : Fin r, c^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (small i) 2
      _ = _ := by simp
  rw [vol]
  refine (lambda_le_member B ⟨z,rfl⟩ nzero).trans ?_
  change Real.sqrt ((normSq v : ℚ):ℝ) ≤ Real.sqrt r * c
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hc),length,mul_pow,Real.sq_sqrt (Nat.cast_nonneg r)]
  exact sumle

private theorem split_position {m d} (B : Mat m d) (p : ℕ) (bound : p ≤ d) (z : Coeff d) :
    position B z = position (leading B p bound) (fun i => z (i.castLE bound)) +
      position (intervalCols B p (d-p) (by omega)) (fun j => z ⟨p+j.val,by have := j.isLt; omega⟩) := by
  obtain ⟨t,rfl⟩ : ∃ t, d=p+t := ⟨d-p,by omega⟩
  have ht : p+t-p=t := by omega
  funext i
  dsimp only [position,Matrix.mulVec,dotProduct,Pi.add_apply,leading,intervalCols]
  rw [Fin.sum_univ_add]
  congr 1
  exact Finset.sum_bij' (fun j _ => Fin.cast ht.symm j) (fun j _ => Fin.cast ht j)
    (by simp) (by simp) (by simp) (by simp) (by intros; rfl)

private theorem suffix_projection {m d} (B : Mat m d) (h : FullColRank B)
    (p : ℕ) (hp : p ≤ d) (z : Coeff d) :
    (A4.orthogonalProjection (leading B p hp)).mulVec (position B z) =
      position (block B p (d-p)) (fun j => z ⟨p+j.val,by have := j.isLt; omega⟩) := by
  rw [split_position B p hp, Matrix.mulVec_add, block_projection B h _ _ (by omega)]
  simp only [position, Matrix.mulVec_mulVec, A4.orthogonalProjection_mul_prefix _
    (leading_rank B h p hp), Matrix.zero_mulVec, zero_add]

private theorem leading_lattice_mono {m d} (B : Mat m d) {p k} (hpk : p ≤ k) (hkd : k ≤ d) :
    FasterSVP.GDD26.lattice (leading B p (hpk.trans hkd)) ⊆ FasterSVP.GDD26.lattice (block B 0 k) := by
  rintro v ⟨z,rfl⟩
  refine ⟨first z, ?_⟩
  change position (block B 0 k) (first z) = _
  rw [position_first _ hpk,block_zero B hkd,block_zero _ hpk]
  rfl

/-- ALNS20 Thm. 3.2, the large GS pivot forces a shortest vector into the head. -/
theorem escaped_tail {m d} (B : Mat m d) (h : FullColRank B) (k : ℕ)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (hs : SlideBounds B k) (large : ¬ ShortTail B k) :
    lambda1 (block B 0 k) = lambda1 B := by
  classical
  obtain ⟨i,hi,hi',long⟩ : ∃ i, d-k ≤ i ∧ i ≤ max (k-1) (d-k) ∧
      2*lambda1 B < Real.sqrt (gsAt B i : ℝ) := by
    unfold ShortTail at large
    push Not at large
    exact large
  have hin : i < d := by omega
  have hp : i ≤ k := by omega
  obtain ⟨v,hv⟩ := exists_isShortest B (by omega) h
  obtain ⟨z,rfl⟩ := hv.1
  let F := leading B i hin.le
  let P := A4.orthogonalProjection F
  let v := position B z
  have vn : FasterSVP.GDD26.norm v = lambda1 B := isShortest_norm_eq_lambda1 hv
  have pe := suffix_projection B h i hin.le z
  have vz : P.mulVec v = 0 := by
    by_contra hn
    have mem : P.mulVec v ∈ FasterSVP.GDD26.lattice (block B i (d-i)) := ⟨_,pe.symm⟩
    have b := hs.2.1 i hi hi' ⟨0,by omega⟩ rfl
    rw [first_block_col _ (by omega)] at b
    have tailBound := (lambda_le_member _ mem hn).trans (A4.norm_orthogonalProjection_le F
      (leading_rank B h i hin.le) v)
    change FasterSVP.GDD26.norm (rationalGS B ⟨i,hin⟩) ≤ _ at b
    simp only [gsAt,dite_eq_left hin,gsSq] at long
    change 2*lambda1 B < FasterSVP.GDD26.norm (rationalGS B ⟨i,hin⟩) at long
    linarith
  have tailRank := block_rank B h i (d-i) (by omega)
  have tz := (Matrix.mulVec_injective_iff.mpr tailRank)
    (pe.symm.trans (vz.trans (Matrix.mulVec_zero _).symm))
  have tailZero : (fun j : Fin (d-i) => z ⟨i+j.val,by have := j.isLt; omega⟩) = 0 := by
    funext j
    have e := congrFun tz j
    change (z _ : ℚ) = 0 at e
    exact_mod_cast e
  have vm : v ∈ FasterSVP.GDD26.lattice (leading B i hin.le) := by
    refine ⟨fun j => z (j.castLE hin.le), ?_⟩
    change _ = position B z
    rw [split_position B i hin.le,tailZero]
    have zero : ∀ (A : Mat m (d-i)), position A 0 = 0 := fun A => Matrix.mulVec_zero A
    rw [zero,add_zero]
    rfl
  have head := leading_lattice_mono B hp (by omega) vm
  have hmin : IsShortest (block B 0 k) v := by
    refine ⟨head,hv.2.1,fun u hu nu => hv.2.2 u ?_ nu⟩
    obtain ⟨c,rfl⟩ := hu
    exact ⟨first c,position_first B (by omega : k ≤ d) c⟩
  exact (isShortest_norm_eq_lambda1 hmin).symm.trans vn

private noncomputable abbrev logCov {m r} (A : Mat m r) := Real.log (latDet A)
private noncomputable abbrev logPrefix {m d} (B : Mat m d) (i : ℕ) (hi : i ≤ d) :=
  logCov (leading B i hi)
private noncomputable abbrev logHeight {m d} (B : Mat m d) (i : ℕ) :=
  Real.log (Real.sqrt (gsAt B i : ℝ))

private theorem cov_pos {m r} (A : Mat m r) (h : FullColRank A) : 0 < latDet A :=
  Real.sqrt_pos.mpr (by exact_mod_cast gram_positive A h)

private theorem log_split {m d p r} (B : Mat m d) (h : FullColRank B) (bound : p+r ≤ d) :
    logPrefix B (p+r) bound = logPrefix B p (by omega) + logCov (block B p r) := by
  have hp := gram_positive _ (leading_rank B h p (by omega))
  change Real.log (√(gramDet _ : ℝ)) = Real.log (√(gramDet _ : ℝ)) + Real.log (√(gramDet _ : ℝ))
  rw [gram_split B h bound,Rat.cast_mul,Real.sqrt_mul (by exact_mod_cast hp.le),
    Real.log_mul (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
      (Real.sqrt_pos.mpr (by exact_mod_cast (gram_positive _ (block_rank B h p r bound)))).ne']

private theorem log_step {m d} (B : Mat m d) (h : FullColRank B) (p : ℕ) (hp : p < d) :
    logPrefix B (p+1) hp = logPrefix B p hp.le + logHeight B p := by
  have hh := gram_positive _ (leading_rank B h p hp.le)
  change Real.log (√(gramDet _ : ℝ)) = Real.log (√(gramDet _ : ℝ)) + Real.log (√(gsAt B p : ℝ))
  rw [gram_step B h p hp,gsAt,dite_eq_left hp,Rat.cast_mul,Real.sqrt_mul (by exact_mod_cast hh.le),
    Real.log_mul (Real.sqrt_pos.mpr (by exact_mod_cast hh)).ne'
      (Real.sqrt_pos.mpr (by exact_mod_cast (gs_positive B h ⟨p,hp⟩))).ne']

private theorem dual_log_cov {m r} (A : Mat m r) (h : FullColRank A) :
    logCov (reverseDual A) = -logCov A := by
  change Real.log (√(gramDet _ : ℝ)) = -Real.log (√(gramDet _ : ℝ))
  rw [rev_gramDet A h,Rat.cast_inv,Real.sqrt_inv,Real.log_inv]

private theorem log_hermite_head {m r} (A : Mat m r) (h : FullColRank A) (hr : 0 < r)
    (hd : HeadBound A 2) :
    (r : ℝ) * Real.log (FasterSVP.GDD26.norm (col A ⟨0,hr⟩)) ≤
      r * Real.log (2 * Real.sqrt r) + logCov A := by
  have normpos : 0 < FasterSVP.GDD26.norm (col A ⟨0,hr⟩) := by
    rw [← norm_toE]
    apply norm_pos_iff.mpr
    intro ez
    exact h.ne_zero _ (toE_injective (ez.trans (show 0 = toE (0 : Point m) by ext; simp [toE])))
  have bound := (hd ⟨0,hr⟩ rfl).trans (mul_le_mul_of_nonneg_left (intrinsic_hermite A h hr)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc] at bound
  have le := Real.log_le_log normpos bound
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (cov_pos A h) _).ne',
    Real.log_rpow (cov_pos A h)] at le
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left le rp.le
    _ = _ := by unfold logCov; field_simp

/-- Eliminate the first height from the two Hermite inequalities, then include the remaining short heights. All volumes and heights here are logarithms. -/
private theorem twin_log_bound {q k H Z L G a b : ℝ} (hq : 1 < q) (hk : 0 < k)
    (primal : q*a ≤ q*G+H) (dual : q*(-b) ≤ q*G-(H+b-a))
    (small : b ≤ L) (suffix : Z ≤ H+(k-q)*L) :
    (1/k)*Z ≤ L + ((q+1)/(q-1)*(q/(2*k)))*(2*G) := by
  have h1 : H * (q-1) ≤ q*(q+1)*G + q*(q-1)*b := by
    nlinarith only [primal, mul_le_mul_of_nonneg_left dual (by linarith : 0 ≤ q)]
  have h2 := mul_le_mul_of_nonneg_left small (show 0 ≤ q*(q-1) by
    exact mul_nonneg (by linarith) (by linarith))
  field_simp [show 0 < q-1 by linarith, hk]
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right suffix (show 0 ≤ q-1 by linarith)]

/-- ALNS20 Fact 2.1(4) and Thm. 3.2, twin-block volume on the short-tail branch.
Use dimension in place of the Hermite constant. -/
theorem twin_volume {m d} (B : Mat m d) (h : FullColRank B) (k : ℕ)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (hs : SlideBounds B k) (small : ShortTail B k) :
    let q := d-k
    latDet (block B 0 k) ^ (1/(k : ℝ)) ≤
      (2 * (4*(q : ℝ)) ^ (((q : ℝ)+1)/(q-1 : ℝ) * (q/(2*k)))) * lambda1 B := by
  let q := d-k
  have q2 : 2 ≤ q := hq
  have qk : q ≤ k := hk
  have kd : k ≤ d := by dsimp [q] at q2; omega
  have qd : q < d := by dsimp [q]; omega
  have hp := block_rank B h 0 q (by omega)
  have ht := block_rank B h 1 q (by omega)
  have left := log_hermite_head _ hp (by omega) hs.1
  have right := log_hermite_head _ (rev_rank _ ht) (by omega) hs.2.2
  have h0 : logPrefix B 1 (by omega) = logHeight B 0 := by
    have step := log_step B h 0 (by omega)
    simpa [logPrefix,logCov,latDet,leading] using step
  rw [first_block_col B (p := 0) (r := q) (by omega) (by omega),block_zero B qd.le] at left
  have eh : logHeight B 0 = Real.log (FasterSVP.GDD26.norm (rationalGS B ⟨0,by omega⟩)) := by
    simp only [logHeight,gsAt,dite_eq_left (by omega : 0 < d),gsSq,FasterSVP.GDD26.norm]
  rw [← eh] at left
  rw [rev_head_norm _ ht (by omega),Real.log_inv,gs_block_last B h (p := 1) (r := q)
    (by omega) (by omega),show 1+q-1=q by omega,dual_log_cov _ ht] at right
  have eq := log_split B h (p := 1) (r := q) (by omega)
  have qstep := log_step B h q qd
  have swap : logPrefix B (1+q) (by omega) = logPrefix B (q+1) qd := by congr 1; omega
  rw [swap,qstep,h0] at eq
  have dq : logCov (block B 1 q) = logPrefix B q qd.le + logHeight B q - logHeight B 0 := by
    linarith only [eq]
  rw [dq] at right
  let L := Real.log (2*lambda1 B)
  have small_q := small q le_rfl (Nat.le_max_right _ _)
  have lp : 0 < 2*lambda1 B := (sqrt_gs B h qd).trans_le small_q
  have ll : 0 < lambda1 B := by linarith
  have hb : logHeight B q ≤ L := Real.log_le_log (sqrt_gs B h qd) small_q
  have accum (n : ℕ) (hn : n ≤ k) (qn : q ≤ n) :
      logPrefix B n (hn.trans kd) ≤ logPrefix B q qd.le + ((n:ℝ)-q)*L := by
    induction n,qn using Nat.le_induction with
    | base => simp
    | succ n ihq ih =>
      have nd : n < d := by omega
      have sh := small n ihq (by omega)
      have hl := Real.log_le_log (sqrt_gs B h nd) sh
      change logHeight B n ≤ L at hl
      rw [log_step B h n nd,Nat.cast_succ]
      linarith [ih (by omega)]
  have qr : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have kr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have calcBound := twin_log_bound qr kr left right hb (accum k le_rfl qk)
  have qpos : (0:ℝ) < q := by linarith
  have twoG : 2*Real.log (2*Real.sqrt q) = Real.log (4*(q:ℝ)) := by
    calc
      _ = Real.log ((2*Real.sqrt q)^2) := by simpa only [Nat.cast_ofNat] using (Real.log_pow (2*Real.sqrt q) 2).symm
      _ = _ := by rw [mul_pow,Real.sq_sqrt qpos.le]; norm_num
  rw [twoG] at calcBound
  change latDet (block B 0 k) ^ (1/(k:ℝ)) ≤
    (2*(4*(q:ℝ))^(((q:ℝ)+1)/(q-1:ℝ)*(q/(2*k))))*lambda1 B
  rw [block_zero B kd]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (cov_pos _ (leading_rank B h k kd)) _)
    (by positivity)).mp
  rw [Real.log_rpow (cov_pos _ (leading_rank B h k kd)),Real.log_mul (by positivity) ll.ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity)]
  dsimp only [L] at calcBound
  rw [Real.log_mul (by norm_num) ll.ne'] at calcBound
  linarith only [calcBound]

/-- ALNS20 Thm. 3.2, using the head/tail alternative and Fact 2.1(4).
Here the Hermite constants are for intrinsic rank, including rectangular blocks. -/
theorem head_lattice_bound {m d} (B : Mat m d) (h : FullColRank B) (k : ℕ)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (hs : SlideBounds B k) :
    lambda1 (block B 0 k) ≤ factor d k * lambda1 B := by
  let q := d-k
  let e := ((q : ℝ)+1)/(q-1 : ℝ) * (q/(2*k))
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hq.trans hk
  by_cases small : ShortTail B k
  · have h₁ := intrinsic_hermite (block B 0 k) (block_rank B h 0 k (by omega)) (by omega)
    have h₂ := twin_volume B h k hq hk hs small
    change latDet (block B 0 k) ^ (1/(k : ℝ)) ≤ (2*(4*(q : ℝ))^e)*lambda1 B at h₂
    apply h₁.trans
    calc
      _ ≤ Real.sqrt k * ((2*(4*(q : ℝ))^e)*lambda1 B) :=
        mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)
      _ = _ := by change _ = 2*Real.sqrt k*(4*(q : ℝ))^e*lambda1 B; ring
  · rw [escaped_tail B h k hq hk hs small]
    apply le_mul_of_one_le_left (lambda1_nonneg _)
    have ep : 0 ≤ e := by
      have den : 0 ≤ (q : ℝ)-1 := by linarith
      dsimp [e]; positivity
    have sk : 1 ≤ Real.sqrt k := (Real.one_le_sqrt).mpr (by linarith)
    change 1 ≤ 2*Real.sqrt k*(4*(q : ℝ))^e
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow (by linarith) ep)

/-- ALNS20 Cor. 3.4, coefficient readback for the final exact prefix query. -/
theorem head_readback (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B) (k : ℕ)
    (hk : 0 < k) (hkd : k ≤ d) (ex : ExactUpTo o k) (hu : IsUnit (slide o B k).out.det) :
    (shortVia o B k).out ≠ 0 ∧ FasterSVP.GDD26.norm (position B (shortVia o B k).out) =
      lambda1 (block (applyChange B (slide o B k).out) 0 k) := by
  let U := (slide o B k).out
  let H := block (applyChange B U) 0 k
  have hv := ex H hk le_rfl (block_rank _ (fullColRank_mul_intMatrix B h U hu) 0 k (by omega))
  have ret : (shortVia o B k).out = U.mulVec (first (o H).out) := by
    simp only [shortVia, Bind.bind, query, Pure.pure, paid, matRead, U, H]
  have ev : position B (shortVia o B k).out = position H (o H).out := by
    rw [ret, position_combine, position_first _ hkd]
  refine ⟨?_, ev ▸ isShortest_norm_eq_lambda1 hv⟩
  intro zero
  apply hv.2.1
  rw [← ev,zero]
  exact Matrix.mulVec_zero B

/-- ALNS20 Thms. 3.2–3.3 specialized to the deterministic final prefix call. -/
theorem shortVia_bound (o : Oracle) {m d} (B : Mat m d) (h : FullColRank B) (k : ℕ)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    (shortVia o B k).out ≠ 0 ∧ FasterSVP.GDD26.norm (position B (shortVia o B k).out) ≤
      factor d k * lambda1 B := by
  obtain ⟨hu,U,hU,hit⟩ := slide_stopped o B h k hq hk ex
  have s := stopped_bounds o B h k hq hk ex U hU (congrArg Prod.fst hit)
  rw [hit] at s
  have rank : FullColRank (applyChange B (slide o B k).out) := by
    rw [applyChange_eq]
    exact fullColRank_mul_intMatrix B h _ hu
  have lat : SameLattice (applyChange B (slide o B k).out) B := by
    rw [applyChange_eq]
    exact sameLattice_mul_intMatrix B _ hu
  obtain ⟨hn,eqn⟩ := head_readback o B h k (by omega) (by omega) ex hu
  refine ⟨hn,eqn.le.trans ?_⟩
  have b := head_lattice_bound _ rank k hq hk s
  simpa only [lambda1, show FasterSVP.GDD26.lattice _ = FasterSVP.GDD26.lattice B from lat] using b

/-- ALNS20 Thm. 3.2 for the inner half-rank calls. A cubic factor suffices
for the polynomial layer count in MV13 Lem. 5.1. -/
theorem half_factor {d : ℕ} (hd : 4 ≤ d) : factor d (half d) ≤ 32*((d : ℝ)+1)^3 := by
  let k := half d
  let q := d-k
  have q₂ : (2:ℝ) ≤ q := by exact_mod_cast (by (dsimp [q,k,half]; omega))
  have kq : (q:ℝ) ≤ k := by exact_mod_cast (by (dsimp [q,k,half]; omega))
  have qd' : (q:ℝ) ≤ d := by exact_mod_cast (Nat.sub_le _ _)
  have kd' : (k:ℝ) ≤ d := by exact_mod_cast (by (dsimp [k,half]; omega))
  have d₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have div₁ : ((q:ℝ)+1)/(q-1:ℝ) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have div₂ : (q:ℝ)/(2*k) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  let e := ((q:ℝ)+1)/(q-1:ℝ)*(q/(2*k))
  have dn : 0 ≤ (q:ℝ)-1 := by linarith
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have es : e ≤ 2 := (mul_le_mul div₁ div₂ (by positivity) (by norm_num)).trans (by norm_num)
  have pw := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*(q:ℝ)) es)
  rw [Real.rpow_two] at pw
  have rt : Real.sqrt k ≤ d := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, kd'.trans (by nlinarith)⟩
  change 2*Real.sqrt k*(4*(q:ℝ))^e ≤ _
  calc
    _ ≤ 2*(d:ℝ)*(4*(q:ℝ))^2 := mul_le_mul (by gcongr) pw (by positivity) (by positivity)
    _ ≤ 2*(d:ℝ)*(4*(d:ℝ))^2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (d:ℝ)]

/-- MV13 Lem. 2.1 / 5.1, constructive reversed-dual preprocessing.
Fix the last GS height of each primal prefix, in descending prefix ranks.
Using ALNS20 Alg. 2 on each reversed dual avoids an inheritance assumption
for nonaligned prefix lengths. Ranks below four go straight to basic MV. -/
def conditionAt {m d} (B : Mat m d) (U : Change d) (r : ℕ) : Run (Change d) := do
  let C := (matrixView (applyChange B U)).read
  let P := (matrixView (block C 0 r)).read
  let D := (matrixView (reverseDual P)).read
  let _ ← arithmetic (width B + width C + width P + width D + width (intMatrixRat U)) ()
  let z ← if r < 4 then query basicMV D else shortVia basicMV D (half r)
  let W ← install D z
  let X := (matrixView (returnDual W)).read
  let Y := (matrixView (applyChange P X)).read
  let _ ← arithmetic (width Y + width (intMatrixRat W) + width (intMatrixRat X)) ()
  let T ← lll Y
  tidy B (combine U (embed 0 (combine X T)))

def conditionPrefix {m d} (B : Mat m d) (count : ℕ) : Run (Change d) := do
  let U ← lll B
  ((List.range d).reverse.take count).foldlM (fun V i => conditionAt B V (i+1)) U

def conditioner {m d} (B : Mat m d) : Run (Change d) := conditionPrefix B d

def exactMV : Oracle := fun B => mappedSVP B (conditioner B)

/-- MV13 Lem. 5.1, all committed prefix changes are integral units. -/
theorem conditioner_unit {m d} (B : Mat m d) (h : FullColRank B) : IsUnit (conditioner B).out.det := by
  simp only [conditioner, conditionPrefix, Bind.bind]
  apply fold_out_invariant _ _ (fun V : Change d => IsUnit V.det)
  · intro i hi U hu
    have hi' := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi))
    by_cases small : i + 1 < 4 <;>
      simp only [conditionAt, Bind.bind, matRead, small, ↓reduceIte] <;>
      apply tidy_unit _ (combine_unit hu (embed_unit (r := i+1) 0 (by omega) _ ?_)) <;>
      exact combine_unit (return_unit_all _ (install_unit_all _ _)) (lll_unit _)
  · exact lll_unit B

/-- MV13 Cor. 5.5, for the exact selected preconditioner and coefficient readback. -/
theorem mv_exact (k : ℕ) : ExactUpTo exactMV k := by
  intro m r B hr _ h
  exact mapped_shortest B h hr _ (conditioner_unit B h)

/-- Route d: GDD26 App. A.4, large suffix via ALNS20 §3, small suffix via MV13. -/
def selectCoeff : Oracle := fun {_m d} B =>
  if d < 64 then query exactMV B else shortVia exactMV B (blockLength d)

/-- ALNS20 Thm. 3.2 with k = ceil(2d/3). -/
theorem block_range {d : ℕ} (h : 64 ≤ d) :
    2 ≤ d-blockLength d ∧ d-blockLength d ≤ blockLength d ∧ blockLength d ≤ d := by
  have a : 2*(d : ℚ)/3 ≤ blockLength d := Nat.le_ceil _
  have b : (blockLength d : ℚ) < 2*(d : ℚ)/3+1 := Nat.ceil_lt_add_one (by positivity)
  have x : 2*d ≤ 3*blockLength d := by exact_mod_cast (by linarith : 2*(d : ℚ) ≤ 3*blockLength d)
  have y : 3*blockLength d < 2*d+3 := by exact_mod_cast (by linarith : 3*(blockLength d : ℚ) < 2*d+3)
  omega

/-- The scalar estimate `slide_factor_le` with the Hermite estimates of ALNS20 Thm. 3.2. -/
theorem large_factor {d : ℕ} (hd : 64 ≤ d) : factor d (blockLength d) ≤ 2*d := by
  exact slide_factor_le d hd (blockLength d) (d-blockLength d : ℕ) le_rfl le_rfl (by positivity)

/-- Exact small-rank branch and the 2d bound suffice separately; no factor is
required of zero-rank or singular blocks. GDD26 Prop. 3.2, App. A.4. -/
theorem selected_bound {m d} (B : Mat m d) (hd : 0 < d) (h : FullColRank B) :
    (selectCoeff B).out ≠ 0 ∧ FasterSVP.GDD26.norm (position B (selectCoeff B).out) ≤ 2*d*lambda1 B := by
  by_cases small : d < 64
  · have hs := mv_exact d B hd le_rfl h
    have hz : (exactMV B).out ≠ 0 := by
      intro e
      apply hs.2.1
      simp [position,e]
      exact Matrix.mulVec_zero B
    rw [show selectCoeff B = query exactMV B from ite_eq_left small]
    exact ⟨hz, (isShortest_norm_eq_lambda1 hs).le.trans
      (le_mul_of_one_le_left (lambda1_nonneg B) (by exact_mod_cast (by omega : 1 ≤ 2*d)))⟩
  · have big : 64 ≤ d := by omega
    obtain ⟨hq,hk,_⟩ := block_range big
    have e := shortVia_bound exactMV B h _ hq hk (mv_exact _)
    rw [show selectCoeff B = shortVia exactMV B (blockLength d) from ite_eq_right small]
    exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (large_factor big) (lambda1_nonneg B))⟩

end LinftySVP.Layered.Main.C5
