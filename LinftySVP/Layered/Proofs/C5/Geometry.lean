import LinftySVP.Layered.Main.Obligations
import LinftySVP.Layered.Proofs.C5.Slide

/-! Deterministic column-by-column preprocessing. Both fields of Reduction
project from exactly the same run. The other image data belong to the caller. -/

namespace LinftySVP.Layered.Main.C5
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing

def liftSuffix {n} (B : RationalBasis n) (j : Fin n) (U : Change (n-j.val)) :=
  applyChange B (embed j.val U)

def oneRound {n} (B : RationalBasis n) (j : Fin n) : Run (RationalBasis n) := do
  let M := (matrixView (projected B j)).read
  let _ ← arithmetic (width B + width M) ()
  let z ← selectCoeff M
  let U ← install M z
  let C := (matrixView (liftSuffix B j U)).read
  let S := (matrixView (reduceSuffix C j.val)).read
  let _ ← arithmetic (width B + width C + width S + width (intMatrixRat U)) ()
  pure S

def rounds {n} (A : RationalBasis n) : ℕ → Run (RationalBasis n)
  | 0 => paid 1 A
  | i+1 => do
    let B ← rounds A i
    if h : i < n then oneRound B ⟨i,h⟩ else pure B

def runReduction {n} (A : RationalBasis n) : Run (RationalBasis n) := do
  let B ← rounds A n
  let C := (matrixView (reduceSuffix B 0)).read
  arithmetic (width B + width C) C

def reduction : Reduction where
  select A := (runReduction A).out
  cost A := (runReduction A).work

def withReduction (other : Image) : Image := {other with reduction := reduction}

/-! ### Lifting a suffix change of basis

The embedded change "embed start U" keeps the first "start" columns of a basis
and replaces the remaining "len" columns by the columns of the integer matrix
"U".  The helpers below describe the index shift at "start" and the resulting
block structure. -/

/-- The prefix element of the split of "Fin n" at "start". -/
private def finSplitPrefix {n : ℕ} (start len : ℕ) (h : start + len = n) (j : Fin start) : Fin n :=
  ⟨j.val, by omega⟩

/-- The suffix element of the split of "Fin n" at "start". -/
private def finSplitSuffix {n : ℕ} (start len : ℕ) (h : start + len = n) (t : Fin len) : Fin n :=
  ⟨start + t.val, by omega⟩

@[simp] private lemma finSplitPrefix_val {n : ℕ} (start len : ℕ) (h : start + len = n)
    (j : Fin start) : (finSplitPrefix start len h j).val = j.val := rfl

@[simp] private lemma finSplitSuffix_val {n : ℕ} (start len : ℕ) (h : start + len = n)
    (t : Fin len) : (finSplitSuffix start len h t).val = start + t.val := rfl

private def finSplitTo {n : ℕ} (start len : ℕ) (h : start + len = n) (i : Fin n) :
    Fin start ⊕ Fin len :=
  dite (i.val < start) (fun hi => Sum.inl ⟨i.val, hi⟩)
    (fun hi => Sum.inr ⟨i.val - start, by omega⟩)

private def finSplitInv {n : ℕ} (start len : ℕ) (h : start + len = n)
    (x : Fin start ⊕ Fin len) : Fin n :=
  match x with
  | Sum.inl j => finSplitPrefix start len h j
  | Sum.inr t => finSplitSuffix start len h t

private lemma finSplitInv_finSplitTo {n : ℕ} (start len : ℕ) (h : start + len = n) (i : Fin n) :
    finSplitInv start len h (finSplitTo start len h i) = i := by
  by_cases hi : i.val < start
  · have hi' : i.val < start := hi
    simp only [finSplitTo, dite_eq_left hi', finSplitInv, finSplitPrefix]
  · have hle : start ≤ i.val := by omega
    simp only [finSplitTo, dite_eq_right hi, finSplitInv, finSplitSuffix]
    apply Fin.ext
    show start + (i.val - start) = i.val
    exact Nat.add_sub_of_le hle

private lemma finSplitTo_finSplitInv {n : ℕ} (start len : ℕ) (h : start + len = n)
    (x : Fin start ⊕ Fin len) :
    finSplitTo start len h (finSplitInv start len h x) = x := by
  rcases x with j | t
  · have hj : j.val < start := j.isLt
    simp only [finSplitInv, finSplitPrefix]
    have hcond : (⟨j.val, by omega⟩ : Fin n).val < start := by
      show j.val < start
      exact j.isLt
    rw [finSplitTo, dite_eq_left hcond]
  · have hcond : ¬ ((⟨start + t.val, by omega⟩ : Fin n).val < start) := by
      show ¬ (start + t.val < start)
      omega
    simp only [finSplitInv, finSplitSuffix]
    rw [finSplitTo, dite_eq_right hcond]
    congr 1
    apply Fin.ext
    show start + t.val - start = t.val
    omega

private def finSplit {n : ℕ} (start len : ℕ) (h : start + len = n) :
    Fin n ≃ Fin start ⊕ Fin len where
  toFun := finSplitTo start len h
  invFun := finSplitInv start len h
  left_inv := fun i => finSplitInv_finSplitTo start len h i
  right_inv := fun x => finSplitTo_finSplitInv start len h x

/-- A sum over "Fin n" splits into the part below "start" and the part from
"start" on; this is the index shift of the lifted suffix. -/
private lemma sum_split {n : ℕ} {M : Type*} [AddCommMonoid M] (start len : ℕ)
    (h : start + len = n) (f : Fin n → M) :
    (∑ l : Fin n, f l) =
      (∑ j : Fin start, f (finSplitPrefix start len h j)) +
      (∑ t : Fin len, f (finSplitSuffix start len h t)) := by
  have hmain : (∑ l : Fin n, f l) =
      ∑ x : Fin start ⊕ Fin len, f (finSplitInv start len h x) := by
    symm
    exact Fintype.sum_equiv (finSplit start len h).symm
      (fun x => f (finSplitInv start len h x)) f (fun _ => rfl)
  rw [hmain, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin start, f (finSplitInv start len h (Sum.inl j))) =
      ∑ j : Fin start, f (finSplitPrefix start len h j) := by
    apply Fintype.sum_congr
    intro j
    congr 1
  have h2 : (∑ t : Fin len, f (finSplitInv start len h (Sum.inr t))) =
      ∑ t : Fin len, f (finSplitSuffix start len h t) := by
    apply Fintype.sum_congr
    intro t
    congr 1
  rw [h1, h2]

/-- Before "start" the embedded change is the identity. -/
private lemma embed_apply_low {n start len : ℕ} (h : start + len = n) (U : Change len)
    (i k : Fin n) (hi : i.val < start) (hk : k.val < start) :
    embed start U i k = if i = k then 1 else 0 := by
  have hcond : ¬ (start ≤ i.val ∧ i.val - start < len ∧ start ≤ k.val ∧ k.val - start < len) := by
    intro hc
    exact absurd hc.1 (by omega)
  rw [embed, dite_eq_right hcond]

/-- A column before "start" and a row from "start" on do not interact. -/
private lemma embed_apply_mixed {n start len : ℕ} (h : start + len = n) (U : Change len)
    (i k : Fin n) (hi : i.val < start) (hk : start ≤ k.val) :
    embed start U i k = 0 := by
  have hcond : ¬ (start ≤ i.val ∧ i.val - start < len ∧ start ≤ k.val ∧ k.val - start < len) := by
    intro hc
    exact absurd hc.1 (by omega)
  rw [embed, dite_eq_right hcond]
  have hne : i ≠ k := by omega
  simp [hne, Ne.symm hne]

/-- A row from "start" on and a column before "start" do not interact. -/
private lemma embed_apply_mixed2 {n start len : ℕ} (h : start + len = n) (U : Change len)
    (i k : Fin n) (hi : start ≤ i.val) (hk : k.val < start) :
    embed start U i k = 0 := by
  have hcond : ¬ (start ≤ i.val ∧ i.val - start < len ∧ start ≤ k.val ∧ k.val - start < len) := by
    intro hc
    exact absurd hc.2.1 (by omega)
  rw [embed, dite_eq_right hcond]
  have hne : i ≠ k := by omega
  simp [hne, Ne.symm hne]

/-- From "start" on the embedded change carries the columns of "U". -/
private lemma embed_apply_high {n start len : ℕ} (h : start + len = n) (U : Change len)
    (i k : Fin n) (hi : start ≤ i.val) (hk : start ≤ k.val) :
    embed start U i k = U ⟨i.val - start, by omega⟩ ⟨k.val - start, by omega⟩ := by
  have hcond : start ≤ i.val ∧ i.val - start < len ∧ start ≤ k.val ∧ k.val - start < len :=
    ⟨hi, (by omega), hk, (by omega)⟩
  rw [embed, dite_eq_left hcond]

/-- Two embedded changes multiply to the identity when the blocks do. -/
private lemma embed_mul_embed {n start len : ℕ} (h : start + len = n)
    (U V : Change len) (hUV : U * V = 1) :
    embed start U * embed start V = (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases h1 : i.val < start
  · by_cases h2 : k.val < start
    · calc
        (∑ l : Fin n, (embed start U i l) * (embed start V l k))
            = (embed start U i i) * (embed start V i k) := by
              refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
              intro b _ hne
              by_cases hb : b.val < start
              · rw [embed_apply_low h U i b h1 hb, embed_apply_low h V b k hb h2]
                rw [ite_eq_right (Ne.symm hne)]
                simp
              · rw [embed_apply_mixed h U i b h1 (by omega : start ≤ b.val)]
                simp
        _ = if i = k then 1 else 0 := by
              rw [embed_apply_low h U i i h1 (by omega), embed_apply_low h V i k (by omega) h2]
              simp
        _ = (1 : Matrix (Fin n) (Fin n) ℤ) i k := by
              rw [Matrix.one_apply]
    · have hne : i ≠ k := by omega
      refine (Finset.sum_eq_zero ?_).trans ?_
      · intro b _
        by_cases hb : b.val < start
        · rw [embed_apply_mixed h V b k hb (by omega : start ≤ k.val)]
          simp
        · rw [embed_apply_mixed h U i b h1 (by omega : start ≤ b.val)]
          simp
      · rw [Matrix.one_apply, ite_eq_right hne]
  · by_cases h2 : k.val < start
    · have hne : i ≠ k := by omega
      refine (Finset.sum_eq_zero ?_).trans ?_
      · intro b _
        by_cases hb : b.val < start
        · rw [embed_apply_mixed2 h U i b (by omega : start ≤ i.val) hb]
          simp
        · rw [embed_apply_mixed2 h V b k (by omega : start ≤ b.val) h2]
          simp
      · rw [Matrix.one_apply, ite_eq_right hne]
    · rw [sum_split start len h]
      have hp : (∑ j : Fin start, (embed start U i (finSplitPrefix start len h j)) *
          (embed start V (finSplitPrefix start len h j) k)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        have hlt : (finSplitPrefix start len h j).val < start := by
          simp only [finSplitPrefix_val]
          omega
        rw [embed_apply_mixed2 h U i (finSplitPrefix start len h j)
            (by omega : start ≤ i.val) hlt]
        simp
      have hs : (∑ t : Fin len, (embed start U i (finSplitSuffix start len h t)) *
          (embed start V (finSplitSuffix start len h t) k)) =
          (U * V) ⟨i.val - start, by omega⟩ ⟨k.val - start, by omega⟩ := by
        rw [Matrix.mul_apply]
        apply Fintype.sum_congr
        intro t
        have hle : start ≤ (finSplitSuffix start len h t).val := by
          simp only [finSplitSuffix_val]
          omega
        rw [embed_apply_high h U i (finSplitSuffix start len h t) (by omega) hle]
        rw [embed_apply_high h V (finSplitSuffix start len h t) k hle
            (by omega : start ≤ k.val)]
        have hfin : (⟨(finSplitSuffix start len h t).val - start, by omega⟩ : Fin len) = t := by
          apply Fin.ext
          show (finSplitSuffix start len h t).val - start = t.val
          simp only [finSplitSuffix_val]
          omega
        rw [hfin]
      rw [hp, hs, zero_add]
      rw [hUV]
      simp only [Matrix.one_apply, Fin.mk.inj_iff]
      have heq : i.val - start = k.val - start ↔ i = k := by
        constructor <;> intro hc <;> omega
      by_cases hc : i = k
      · have h1 : i.val - start = k.val - start := heq.mpr hc
        simp [hc, h1]
      · have h1 : i.val - start ≠ k.val - start := fun hh => hc (heq.mp hh)
        simp [hc, h1]

/-- GDD26 App. A.4, embedding a suffix change with prefix identity. -/
theorem lift_columns {n} (B : RationalBasis n) (j : Fin n) (U : Change (n-j.val))
    (hu : IsUnit U.det) :
    SameLattice (liftSuffix B j U) B ∧
    (∀ i : Fin n, i.val < j.val → col (liftSuffix B j U) i = col B i) ∧
    col (liftSuffix B j U) j = (suffixColumns B j).mulVec
      (fun t => (U t ⟨0,by omega⟩ : ℚ)) := by
  have hsl : j.val + (n - j.val) = n := by omega
  have hemb : embed j.val U * embed j.val U⁻¹ = (1 : Matrix (Fin n) (Fin n) ℤ) :=
    embed_mul_embed hsl U U⁻¹ (Matrix.mul_nonsing_inv U hu)
  have hlat : SameLattice (liftSuffix B j U) B :=
    sameLattice_mul_intMatrix_of_inverse B (embed j.val U) (embed j.val U⁻¹) hemb
  refine ⟨hlat, ?_, ?_⟩
  · intro i hi
    rw [liftSuffix, applyChange_eq, col_mul_intMatrix]
    have hentry : ∀ k : Fin n, (embed j.val U k i : ℚ) =
        (if k = i then (1 : ℚ) else 0) := by
      intro k
      by_cases hk : k.val < j.val
      · rw [embed_apply_low hsl U k i hk hi]
        by_cases hc : k = i <;> simp [hc]
      · rw [embed_apply_mixed2 hsl U k i (by omega : j.val ≤ k.val) hi]
        have hne : k ≠ i := by omega
        simp [hne]
    have hmul : B.mulVec (fun k => (embed j.val U k i : ℚ)) =
        B.mulVec (fun k => (if k = i then (1 : ℚ) else 0)) := by
      apply congrArg (B.mulVec)
      funext k
      exact hentry k
    rw [hmul]
    ext r
    simp only [Matrix.mulVec, dotProduct, col]
    calc
      (∑ k : Fin n, B r k * (if k = i then (1 : ℚ) else 0))
          = B r i * (if i = i then (1 : ℚ) else 0) := by
            refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
            intro b _ hne
            rw [ite_eq_right hne]
            simp
      _ = B r i := by simp
  · rw [liftSuffix, applyChange_eq, col_mul_intMatrix]
    ext r
    simp only [Matrix.mulVec, dotProduct]
    have hsc : ∀ t : Fin (n - j.val),
        suffixColumns B j r t = B r (finSplitSuffix j.val (n - j.val) hsl t) := by
      intro t
      show B r ⟨j.val + t.val, by omega⟩ = B r (finSplitSuffix j.val (n - j.val) hsl t)
      congr 1
    rw [sum_split j.val (n - j.val) hsl]
    have hp : (∑ l : Fin j.val, B r (finSplitPrefix j.val (n - j.val) hsl l) *
        ↑(embed j.val U (finSplitPrefix j.val (n - j.val) hsl l) j)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro l _
      have hlt : (finSplitPrefix j.val (n - j.val) hsl l).val < j.val := by
        simp only [finSplitPrefix_val]
        omega
      rw [embed_apply_mixed hsl U (finSplitPrefix j.val (n - j.val) hsl l) j hlt
          (by omega : j.val ≤ j.val)]
      simp
    have hs : (∑ t : Fin (n - j.val), B r (finSplitSuffix j.val (n - j.val) hsl t) *
        ↑(embed j.val U (finSplitSuffix j.val (n - j.val) hsl t) j)) =
        ∑ t : Fin (n - j.val), B r (finSplitSuffix j.val (n - j.val) hsl t) *
          ↑(U t ⟨0, by omega⟩) := by
      apply Fintype.sum_congr
      intro t
      have hle : j.val ≤ (finSplitSuffix j.val (n - j.val) hsl t).val := by
        simp only [finSplitSuffix_val]
        omega
      rw [embed_apply_high hsl U (finSplitSuffix j.val (n - j.val) hsl t) j hle
          (by omega : j.val ≤ j.val)]
      have hfin : (⟨(finSplitSuffix j.val (n - j.val) hsl t).val - j.val, by omega⟩ :
          Fin (n - j.val)) = t := by
        apply Fin.ext
        show (finSplitSuffix j.val (n - j.val) hsl t).val - j.val = t.val
        simp only [finSplitSuffix_val]
        omega
      have hzero : (⟨j.val - j.val, by omega⟩ : Fin (n - j.val)) = ⟨0, by omega⟩ := by
        apply Fin.ext
        show j.val - j.val = 0
        omega
      rw [hfin, hzero]
    rw [hp, hs, zero_add]
    apply Fintype.sum_congr
    intro t
    rw [hsc t]
/-- GDD26 Prop. 3.2, App. A.4, actual completed, lifted and rounded column. -/
theorem round_geometry {n} (B : RationalBasis n) (hB : B.det ≠ 0) (j : Fin n) :
    SameLattice (oneRound B j).out B ∧
    (∀ i : Fin n, i.val < j.val → col (oneRound B j).out i = col B i) ∧
    ‖gs (oneRound B j).out j‖ ≤ 2*((n-j.val : ℕ) : ℝ)*lambda1 (remainingBasis B j) := by
  let M := (matrixView (projected B j)).read
  let z := (selectCoeff M).out
  let U := (install M z).out
  let C := liftSuffix B j U
  have hm : M = remainingBasis B j := (matrixView_read _).trans (projected_eq B hB j)
  have rank : FullColRank M := hm ▸ fullColRank_remainingBasis B hB j
  have hd : 0 < n-j.val := by omega
  obtain ⟨hz,vbound⟩ := selected_bound M hd rank
  obtain ⟨hu,firstCol⟩ := install_head M rank hd z hz
  obtain ⟨same,fixed,head⟩ := lift_columns B j U hu
  have out : (oneRound B j).out = reduceSuffix C j.val :=
    (matrixView_read _).trans (congrArg (fun R : RationalBasis n => reduceSuffix R j.val) (matrixView_read C))
  rw [out]
  refine ⟨(reduceSuffix_sameLattice C _).trans same, fun i hi =>
    (reduceSuffix_fixedPrefix C _ i hi).trans (fixed i hi), ?_⟩
  rw [reduceSuffix_gs]
  have head' : col C j = (suffixColumns B j).mulVec (fun a => (primitiveCoeffs z a : ℚ)) := by
    convert head using 2
    funext t
    exact_mod_cast (firstCol t).symm
  have g := primitive_lift_gs_bound B C j hB same fixed z hz head'
  have b : FasterSVP.GDD26.norm (position M z) ≤ 2*((n-j.val : ℕ) : ℝ)*lambda1 M := vbound
  rw [hm] at b
  exact g.trans b

/-- GDD26 App. A.4, the actual round history, including the last index. -/
theorem rounds_succ {n i} (A : RationalBasis n) (hi : i < n) :
    (rounds A (i+1)).out = (oneRound (rounds A i).out ⟨i,hi⟩).out := by
  simp [rounds,hi,Bind.bind]

/-- GDD26 Prop. 3.2, lattice invariant for the concrete run. -/
theorem rounds_lattice {n} (A : RationalBasis n) (hA : A.det ≠ 0) (i : ℕ) (hi : i ≤ n) :
    SameLattice (rounds A i).out A := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have p := ih (by omega)
    rw [rounds_succ A (by omega : i < n)]
    exact (round_geometry _ (det_ne_zero_of_sameLattice p hA) _).1.trans p

/-- GDD26 Prop. 3.2, preserve earlier GS vectors and transport each new
projected minimum to the last minimum of the original lattice. -/
theorem rounds_lengths {n} (A : RationalBasis n) (hA : A.det ≠ 0) :
    ∀ j, ‖gs (rounds A n).out j‖ ≤ (Model.reductionFactor n : ℝ)*lambdaN A := by
  let B := fun i => (rounds A i).out
  apply (iteration_invariant A B ((Model.reductionFactor n : ℝ)*lambdaN A) rfl ?_ ?_ ?_).2
  · intro i hi
    rw [show B (i+1) = _ from rounds_succ A hi]
    exact (round_geometry _ (det_ne_zero_of_sameLattice (rounds_lattice A hA i hi.le) hA) _).1
  · intro i hi j hj
    rw [show B (i+1) = _ from rounds_succ A hi]
    exact gs_eq_of_prefix_fixed
      (round_geometry _ (det_ne_zero_of_sameLattice (rounds_lattice A hA i hi.le) hA) _).2.1 j hj
  · intro j
    have same := rounds_lattice A hA j.val j.isLt.le
    have valid := det_ne_zero_of_sameLattice same hA
    rw [show B (j.val+1) = _ from rounds_succ A j.isLt]
    have g := (round_geometry _ valid j).2.2
    have l := (lambda1_remainingBasis_le_lambdaN _ valid j).trans_eq (lambdaN_eq_of_sameLattice same)
    exact g.trans (mul_le_mul (by
      unfold Model.reductionFactor
      push_cast
      gcongr
      exact_mod_cast (by omega : n-j.val ≤ n+1)) l (lambda1_nonneg _) (by positivity))

/-- Frozen Obligations.reductionGeometry (GDD26 Prop. 3.2, App. A.4). -/
theorem reductionGeometry_holds (other : Image) :
    let image := withReduction other
    ReductionSpec image.reduction := by
  dsimp only
  intro n A valid
  let B := (rounds A n).out
  have finalBasis : (withReduction other).reduction.select A = reduceSuffix B 0 := tabulate_eq _
  rw [finalBasis]
  have ⟨hL,hS,hG,_⟩ := reduceSuffix_spec B 0 (by intros; omega)
  exact ⟨hL.trans (rounds_lattice A valid.2 n le_rfl), hS, fun j =>
    (congrArg (fun v => ‖v‖) (hG j)).le.trans (rounds_lengths A valid.2 j)⟩

end LinftySVP.Layered.Main.C5
