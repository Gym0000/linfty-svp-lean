import LinftySVP.Lattice.Shortest
import LinftySVP.Analysis.BoxWeights

/-!
# The explicit L4 and L5 geometry-of-numbers inputs

L4 is the upper bound in Minkowski's second theorem for the cube, in its
equivalent attained-vector form: there are `n` independent lattice vectors
whose infinity lengths have product at most the covolume. These vectors need
not be a lattice basis. This formulation follows by choosing independent
vectors attaining the successive minima; it introduces no algorithmic claim.
The paper fixes Henk, *Successive minima and lattice points* (2002), as its
source: arXiv:math/0204158v1, Theorem 1.3 (p. 2), applied to `[-1,1]^n`.
The original PDF was checked in this implementation; its SHA256 is
`403d8f400cfd8a823260466713ef90bc7425c5be0677b986388b43da78608b60`.
The consequences below bound the shortest infinity norm and the last
Euclidean successive minimum.

L5 is the Euclidean transference bound from Banaszczyk, *New bounds in some
transference theorems in the geometry of numbers*, Math. Ann. 296 (1993).
Theorem (2.1), p. 631, at `i = n`, is precisely the required bound.
The original scan is provided by Göttingen's GDZ, `PPN235181684_0296/LOG_0038`;
the downloaded PDF SHA256 is
`f00ed8cc0177e85c4864336dd858d6d6fb1bfc44c7d6e7821733563c15498468`.
It uses the frozen Euclidean minima and the already published inverse-transpose
dual basis. Both inputs are explicit structures, never global axioms. They are
proved as `cubeMinkowski_holds` in `LinftySVP/Layered/Proofs/CubeMinkowski.lean` and
`euclideanTransference_holds` in `LinftySVP/Layered/Proofs/Banaszczyk/Transference.lean`.
-/

noncomputable section

namespace LinftySVP

open scoped BigOperators

variable {n : ℕ}

/-- The elementary comparison between the project's infinity norm and the
frozen Euclidean norm. It is used only in preprocessing bounds. -/
theorem euclideanNorm_le_sqrt_mul_infNorm (v : Fin n → ℚ) :
    FasterSVP.GDD26.norm v ≤ Real.sqrt n * infNorm v := by
  have hcoord (i : Fin n) : (v i : ℝ) ^ 2 ≤ infNorm v ^ 2 := by
    calc
      _ = |(v i : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_infNorm v i) 2
  have hsum : (∑ i, (v i : ℝ) ^ 2) ≤ (n : ℝ) * infNorm v ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin n, infNorm v ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp
  change Real.sqrt ((FasterSVP.GDD26.normSq v : ℚ) : ℝ) ≤ _
  apply (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (infNorm_nonneg v))).mpr
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [FasterSVP.GDD26.normSq, Rat.cast_sum, Rat.cast_pow] using hsum

namespace Literature

/-- L4, upper Minkowski second theorem for the cube, in the equivalent
independent-vector product formulation. There are no packing or preprocessing
conclusions among its fields. -/
structure CubeMinkowski : Prop where
  independent_product : ∀ (n : ℕ) (B : RationalBasis n), 1 ≤ n → B.det ≠ 0 →
    ∃ v : Fin n → Fin n → ℚ,
      (∀ j, v j ∈ lattice B) ∧ LinearIndependent ℚ v ∧
        (∏ j, infNorm (v j)) ≤ covolume B

/-- L5, Banaszczyk's Euclidean transference inequality for a full-rank rational
column lattice and its published inverse-transpose dual. -/
structure EuclideanTransference : Prop where
  transference : ∀ (n : ℕ) (B : RationalBasis n), 1 ≤ n → B.det ≠ 0 →
    FasterSVP.GDD26.lambdaN B *
      FasterSVP.GDD26.lambda1 (Analysis.dualBasis B) ≤ n

namespace CubeMinkowski

/-- The first consequence of L4 needed by the forced-term argument. -/
theorem shortestLength_pow_le_covolume (L4 : CubeMinkowski)
    (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    shortestLength B ^ n ≤ covolume B := by
  classical
  obtain ⟨v, hv, hli, hp⟩ := L4.independent_product n B hn hB
  calc
    _ = ∏ _j : Fin n, shortestLength B := by simp
    _ ≤ ∏ j, infNorm (v j) := Finset.prod_le_prod₀
      (fun _ _ => shortestLength_nonneg B)
      (fun j _ => shortestLength_le_infNorm (hv j) (hli.ne_zero j))
    _ ≤ _ := hp

/-- From L4 one can choose `n` independent vectors whose individual infinity
lengths are bounded by the usual last-minimum bound. This is a theorem, not an
extra field of the literature input. -/
theorem exists_independent_infNorm_le (L4 : CubeMinkowski)
    (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    ∃ v : Fin n → Fin n → ℚ,
      (∀ j, v j ∈ lattice B) ∧ LinearIndependent ℚ v ∧
        ∀ j, infNorm (v j) ≤ covolume B / shortestLength B ^ (n - 1) := by
  classical
  obtain ⟨v, hv, hli, hp⟩ := L4.independent_product n B hn hB
  refine ⟨v, hv, hli, fun j => ?_⟩
  have hpos := shortestLength_pos B hn hB
  have hother : shortestLength B ^ (n - 1) ≤
      ∏ i ∈ Finset.univ.erase j, infNorm (v i) := by
    calc
      _ = ∏ _i ∈ (Finset.univ.erase j : Finset (Fin n)), shortestLength B := by
        simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hpos.le)
        (fun i _ => shortestLength_le_infNorm (hv i) (hli.ne_zero i))
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  calc
    _ ≤ infNorm (v j) * ∏ i ∈ Finset.univ.erase j, infNorm (v i) :=
      mul_le_mul_of_nonneg_left hother (infNorm_nonneg _)
    _ = ∏ i, infNorm (v i) :=
      Finset.mul_prod_erase Finset.univ (fun i => infNorm (v i)) (Finset.mem_univ j)
    _ ≤ _ := hp

/-- The bound used by T08, with precisely the frozen Euclidean `lambdaN`. -/
theorem lambdaN_le (L4 : CubeMinkowski)
    (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    FasterSVP.GDD26.lambdaN B ≤
      Real.sqrt n * covolume B / shortestLength B ^ (n - 1) := by
  obtain ⟨v, hv, hli, hbound⟩ := L4.exists_independent_infNorm_le B hn hB
  change sInf {r : ℝ | ∃ w : Fin n → Fin n → ℚ,
    (∀ j, w j ∈ FasterSVP.GDD26.lattice B) ∧ LinearIndependent ℚ w ∧
      ∀ j, FasterSVP.GDD26.norm (w j) ≤ r} ≤ _
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, _, hr⟩
    let j : Fin n := ⟨0, by omega⟩
    exact (Real.sqrt_nonneg _).trans (hr j)
  · refine ⟨v, hv, hli, fun j => ?_⟩
    calc
      _ ≤ Real.sqrt n * infNorm (v j) := euclideanNorm_le_sqrt_mul_infNorm _
      _ ≤ Real.sqrt n * (covolume B / shortestLength B ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left (hbound j) (Real.sqrt_nonneg _)
      _ = _ := by ring

end CubeMinkowski

end Literature

end LinftySVP
