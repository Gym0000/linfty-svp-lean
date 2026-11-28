import LinftySVP.Layered.Impl.ReduceBasis.Kern3Condition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths SlideGramSize FasterSVP.GDD26.A4Math
open private C5.revGram C5.rev_rank C5.primal_unit_all C5.install_out C5.tidy_out C5.change_combine from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ColumnBound C5.input_columns C5.move_local_gs C5.col_entry_abs C5.reduced_columns from LinftySVP.Layered.Proofs.C5.Cost

/-- The primal matrix passed to the LLL in the suffix of a dual move. -/
abbrev dualBasis {m d : ℕ} (o : Oracle) (P : Mat m d) :=
  applyChange P (returnDual (C5.primal o (reverseDual P)).out)

theorem dualBasis_rank {m d : ℕ} (o : Oracle) (P : Mat m d) (full : FullColRank P) :
    FullColRank (dualBasis o P) :=
  fullColRank_mul_intMatrix P full _ (returnDual_spec P full _ (C5.primal_unit_all o _)).1

private theorem reverse_columns {m d : ℕ} (B : Mat m d) :
    reverseDual B=(C5.dual B).submatrix id Fin.revPerm := by
  ext i j
  simp [reverseDual,tabulate_eq]

private theorem double_reverse {m d : ℕ} (B : Mat m d) (rank : FullColRank B) :
    reverseDual (reverseDual B)=B := by
  let e : Equiv.Perm (Fin d) := Fin.revPerm
  let G := B.transpose * B
  have un := A4.gram_isUnit B rank
  rw [reverse_columns,dual_formula _ (C5.rev_rank B rank),C5.revGram B rank]
  rw [reverse_columns B,dual_formula B rank]
  change (((B*G⁻¹).submatrix id e)*(G⁻¹.submatrix e e)⁻¹).submatrix id e=B
  rw [Matrix.inv_submatrix_equiv,Matrix.nonsing_inv_nonsing_inv G un,
    Matrix.submatrix_mul_equiv,Matrix.mul_assoc,Matrix.nonsing_inv_mul G un,Matrix.mul_one]
  ext i j
  exact congrArg (B i) j.rev_rev

/-- Bound the reversed dual directly from a common denominator and a magnitude bound. -/
private theorem reverse_of_common {m d x e b : ℕ} (hx : 2 ≤ x) (Y : Mat m d) (rank : FullColRank Y)
    (hm : m ≤ x) (hd : d ≤ x) (c : Common Y b) (bc : b ≤ x^e) : width (reverseDual Y) ≤ x^(e+40) := by
  have dual := c.mul (c.transpose.mul c).inv
  rw [←dual_formula Y rank] at dual
  have rev := dual.select id Fin.rev
  have same : reverseDual Y=(C5.dual Y).submatrix id Fin.rev := by ext i j; simp [reverseDual,tabulate_eq]
  rw [same]
  apply common_width (k := e+24) hx rev hm hd
  unfold inverseWidth
  c5_matrix_bound hx

private theorem primalCommonBound {t d x e : ℕ} (hx : 2 ≤ x) (w : t ≤ x^e) (dim : d ≤ x) :
    t+(2*t+d+d+1) ≤ x^(e+7) := by c5_matrix_bound hx

/-- The exact primal answer bounds the GS heights of its installed and size-reduced basis.
The common denominator of that lattice also bounds the returned primal after reversal. -/
theorem dualBasis_power {m d x e : ℕ} (hx : 2 ≤ x) (o : Oracle) (P : Mat m d) (full : FullColRank P)
    (pos : 0 < d) (ex : ExactUpTo o d) (hm : m ≤ x) (hd : d ≤ x)
    (queried : width (reverseDual P) ≤ x^e) : width (dualBasis o P) ≤ x^(e+47) := by
  let D := reverseDual P
  let U := (C5.primal o D).out
  let Y := applyChange D U
  have rankD := C5.rev_rank P full
  have unit := C5.primal_unit_all o D
  have reduced : SizeReduced Y := by
    change SizeReduced (applyChange D (install D (o D).out).out)
    rw [C5.install_out,C5.tidy_out,C5.change_combine]
    exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
  have gs := C5.move_local_gs o D rankD pos (Nat.le_refl d) ex (C5.input_columns D _ le_rfl) false
  have mag : C5.ColumnBound Y (2*width D+d+d+1) := C5.reduced_columns Y reduced _ gs
  have c := lattice_common D Y (fun j => lattice_mul_intMatrix_subset D U (col_mem_lattice Y j))
    (fun i j => (C5.col_entry_abs Y i j).trans (mag j))
  have w : width D ≤ x^e := queried
  have b : width D+(2*width D+d+d+1) ≤ x^(e+7) := primalCommonBound hx w hd
  have rc := dualBasis_rank o P full
  have back : reverseDual (dualBasis o P)=Y := (returnDual_spec P full U unit).2
  have eq : dualBasis o P=reverseDual Y := by rw [←back,double_reverse _ rc]
  rw [eq,show e+47=e+7+40 by omega]
  exact reverse_of_common hx Y (fullColRank_mul_intMatrix D rankD U unit) hm hd c b

/-- The LLL after a short-page dual query uses exponent 665 in the original input scale. -/
theorem shortDual_power {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A) (j : Fin a.n)
    (large : 64 ≤ a.n-j.val) {m d} (P : Mat m d) (full : FullColRank P)
    (hit : SlideHistory.record (@exactMV) (reverseDual P) ∈
      (shortVia (@exactMV) (projectedBasis A j) (blockLength (a.n-j.val))).calls) :
    m ≤ scale a ∧ d ≤ scale a ∧ width (dualBasis (@exactMV) P) ≤ (scale a)^665 := by
  let Q := SlideHistory.record (@exactMV) (reverseDual P)
  obtain ⟨rows,dim,wb,_⟩ := ShortPage.all_query_widths reach j large Q hit
  obtain ⟨hq,hk,_⟩ := block_range large
  have ad := SlideOracleV2.shortVia_calls (@exactMV) _ (SlideOracleV2.round_suffix A reach.1.1 j) _
    hq hk (mv_exact _) Q hit
  change m=a.n at rows
  have hm : m ≤ scale a := rows ▸ dimension a
  have hd : d ≤ scale a := dim.trans (dimension a)
  exact ⟨hm,hd,dualBasis_power (two a) (@exactMV) P full ad.positive (mv_exact d) hm hd wb⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
