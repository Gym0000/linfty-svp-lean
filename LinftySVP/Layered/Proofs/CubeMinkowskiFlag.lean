import LinftySVP.Lattice.Shortest

/-!
# An exchange inequality for a shortest independent family

After clearing the input denominator, infinity lengths are integers. Minimize their sum
over full independent families of lattice vectors. Replacing one member by a vector
having nonzero coordinate there gives a lower bound for that vector's length.
-/

noncomputable section

namespace LinftySVP.Layered.Proofs.CubeFlag

open scoped BigOperators

variable {n : ℕ}

private theorem cleared_real_length (B : RationalBasis n) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ realLattice B) :
    ∃ m : ℕ, (m : ℝ) = B.den * ‖x‖ := by
  obtain ⟨v, hv, rfl⟩ := (mem_realLattice_iff B x).mp hx
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
  rw [norm_realEmbedding]
  exact cleared_infNorm B hn z

private theorem independent_update (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    {z : Fin n → ℝ} {j : Fin n} (hj : b.equivFun z j ≠ 0) :
    LinearIndependent ℝ (Function.update (⇑b) j z) := by
  apply b.linearIndependent.update
  refine ⟨1, one_mem _, b.repr z, mem_nonZeroDivisors_of_ne_zero hj, ?_⟩
  simp [b.linearCombination_repr]

/-- A basis selected from the lattice, its cleared integer lengths, and the exchange
inequality. The basis is over the reals, with no assertion about integral generation. -/
theorem exists_minimal_basis (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    ∃ (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (m : Fin n → ℕ),
      (∀ j, b j ∈ realLattice B) ∧ (∀ j, (m j : ℝ) = B.den * ‖b j‖) ∧
      (∀ j, 0 < m j) ∧
      ∀ (z : Fin n → ℝ), z ∈ realLattice B → ∀ j, b.equivFun z j ≠ 0 → ‖b j‖ ≤ ‖z‖ := by
  classical
  let P (s : ℕ) := ∃ (v : Fin n → Fin n → ℝ) (m : Fin n → ℕ),
    (∀ j, v j ∈ realLattice B) ∧ LinearIndependent ℝ v ∧
    (∀ j, (m j : ℝ) = B.den * ‖v j‖) ∧ ∑ j, m j = s
  have hP : ∃ s, P s := by
    let b := realVectorBasis B hB
    have hb (j : Fin n) : b j ∈ realLattice B := by
      rw [realLattice_eq_span_basis B hB]
      exact Submodule.subset_span ⟨j, rfl⟩
    choose m hm using fun j => cleared_real_length B hn (hb j)
    exact ⟨_, b, m, hb, b.linearIndependent, hm, rfl⟩
  obtain ⟨v, m, hv, hli, hm, hsum⟩ := Nat.find_spec hP
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)
  have hb : ⇑b = v := Module.Basis.coe_mk ..
  have hd : (0 : ℝ) < B.den := by exact_mod_cast Nat.pos_of_ne_zero B.den_ne_zero
  refine ⟨b, m, hb ▸ hv, hb ▸ hm, ?_, ?_⟩
  · intro j
    have hpos := mul_pos hd (norm_pos_iff.mpr (hli.ne_zero j))
    rw [← hm j] at hpos
    exact_mod_cast hpos
  · intro z hz j hj
    obtain ⟨a, ha⟩ := cleared_real_length B hn hz
    let v' := Function.update (⇑b) j z
    let m' := Function.update m j a
    have hmem (i : Fin n) : v' i ∈ realLattice B := by
      by_cases h : i = j
      · simpa [v', h] using hz
      · simpa [v', Function.update_of_ne h, hb] using hv i
    have hlen (i : Fin n) : (m' i : ℝ) = B.den * ‖v' i‖ := by
      by_cases h : i = j
      · simpa [m', v', h] using ha
      · simpa [m', v', Function.update_of_ne h, hb] using hm i
    have hle := Nat.find_min' hP
      (show P (∑ i, m' i) from ⟨v', m', hmem, independent_update b hj, hlen, rfl⟩)
    rw [← hsum] at hle
    change ∑ i, m i ≤ ∑ i, Function.update m j a i at hle
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)] at hle
    have hself := Finset.sum_update_of_mem (Finset.mem_univ j) m (m j)
    rw [Function.update_eq_self] at hself
    rw [hself] at hle
    have hR : (m j : ℝ) ≤ a := by exact_mod_cast (by omega)
    rw [hm j, ha] at hR
    rw [show b j = v j from congrFun hb j]
    exact (mul_le_mul_iff_right₀ hd).mp hR

end LinftySVP.Layered.Proofs.CubeFlag
