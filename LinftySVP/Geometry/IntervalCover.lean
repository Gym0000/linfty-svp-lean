import LinftySVP.Geometry.Basic

/-! # Weighted half-open interval covering

This is Lemma 4.2 of the paper.  The maximum weight of a separated subset
of each prefix is a monotone cumulative function.  Its successive increments
give weights on the intervals `[x, x + 1)`.  Two finite telescoping identities
prove both coverage and exact equality with the optimum separated weight.
-/

noncomputable section

namespace LinftySVP.Geometry

private def separatedSubsets (P : Finset ℝ) : Finset (Finset ℝ) := by
  classical
  exact P.powerset.filter OneSeparated

private theorem separatedSubsets_nonempty (P : Finset ℝ) :
    (separatedSubsets P).Nonempty := by
  classical
  exact ⟨∅, by simp [separatedSubsets, OneSeparated]⟩

/-- The maximum weight of a subset with mutual distance at least one.
The empty subset ensures that this maximum always exists. -/
def separatedWeight (P : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  (separatedSubsets P).sup' (separatedSubsets_nonempty P) (fun S => ∑ x ∈ S, w x)

theorem le_separatedWeight {P S : Finset ℝ} (w : ℝ → ℝ)
    (hSP : S ⊆ P) (hS : OneSeparated S) :
    (∑ x ∈ S, w x) ≤ separatedWeight P w := by
  classical
  exact Finset.le_sup' (fun T : Finset ℝ => ∑ x ∈ T, w x)
    (show S ∈ separatedSubsets P from
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSP, hS⟩)

theorem separatedWeight_attained (P : Finset ℝ) (w : ℝ → ℝ) :
    ∃ S : Finset ℝ, S ⊆ P ∧ OneSeparated S ∧ separatedWeight P w = ∑ x ∈ S, w x := by
  classical
  obtain ⟨S, hS, heq⟩ :=
    (separatedSubsets P).exists_mem_eq_sup' (separatedSubsets_nonempty P)
      (fun S => ∑ x ∈ S, w x)
  simp only [separatedSubsets, Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, heq⟩

theorem separatedWeight_mono {P Q : Finset ℝ} (w : ℝ → ℝ) (hPQ : P ⊆ Q) :
    separatedWeight P w ≤ separatedWeight Q w := by
  obtain ⟨S, hSP, hS, hval⟩ := separatedWeight_attained P w
  rw [hval]
  exact le_separatedWeight w (hSP.trans hPQ) hS

@[simp] theorem separatedWeight_empty (w : ℝ → ℝ) : separatedWeight ∅ w = 0 := by
  classical
  obtain ⟨S, hS, _, heq⟩ := separatedWeight_attained ∅ w
  have : S = ∅ := Finset.subset_empty.mp hS
  simpa [this] using heq

private theorem sum_prefix_differences (F : Finset ℝ → ℝ) (hF : F ∅ = 0)
    (P : Finset ℝ) :
    (∑ x ∈ P, (F (P.filter (· ≤ x)) - F (P.filter (· < x)))) = F P := by
  classical
  induction P using Finset.induction_on_max with
  | empty => simp [hF]
  | insert a P ha ih =>
    have hle : (insert a P).filter (· ≤ a) = insert a P := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · exact And.left
      · intro hx
        exact ⟨hx, hx.elim (by rintro rfl; exact le_rfl) (fun h => (ha x h).le)⟩
    have hlt : (insert a P).filter (· < a) = P := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hEq | hx, hxa⟩
        · exact (not_lt_of_ge (le_of_eq hEq.symm) hxa).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    rw [Finset.sum_insert (by (intro h; exact (lt_irrefl a) (ha a h))), hle, hlt]
    have hsum :
        (∑ x ∈ P, (F ((insert a P).filter (· ≤ x)) -
          F ((insert a P).filter (· < x)))) =
        ∑ x ∈ P, (F (P.filter (· ≤ x)) - F (P.filter (· < x))) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.filter_insert, not_le.mpr (ha x hx), not_lt.mpr (ha x hx).le]
    rw [hsum, ih]
    ring

private theorem sum_prefix_differences_le (F : Finset ℝ → ℝ) (hF : F ∅ = 0)
    (P : Finset ℝ) (a : ℝ) :
    (∑ x ∈ P.filter (· ≤ a),
      (F (P.filter (· ≤ x)) - F (P.filter (· < x)))) = F (P.filter (· ≤ a)) := by
  classical
  have hpref (x : ℝ) (hx : x ≤ a) :
      (P.filter (· ≤ a)).filter (· ≤ x) = P.filter (· ≤ x) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx⟩, h.2⟩⟩
  have hpref' (x : ℝ) (hx : x ≤ a) :
      (P.filter (· ≤ a)).filter (· < x) = P.filter (· < x) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hx⟩, h.2⟩⟩
  convert sum_prefix_differences F hF (P.filter (· ≤ a)) using 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [hpref x (Finset.mem_filter.mp hx).2, hpref' x (Finset.mem_filter.mp hx).2]

/-- The increment of the optimal separated weight at a point of the ordered set. -/
def intervalCoverWeight (P : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  separatedWeight (P.filter (· ≤ x)) w - separatedWeight (P.filter (· < x)) w

theorem intervalCoverWeight_nonneg (P : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) :
    0 ≤ intervalCoverWeight P w x := by
  apply sub_nonneg.mpr
  apply separatedWeight_mono
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.le⟩

theorem sum_intervalCoverWeight (P : Finset ℝ) (w : ℝ → ℝ) :
    (∑ x ∈ P, intervalCoverWeight P w x) = separatedWeight P w := by
  exact sum_prefix_differences (fun Q => separatedWeight Q w) (separatedWeight_empty w) P

private theorem sum_intervalCoverWeight_prefix (P : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) :
    (∑ x ∈ P.filter (· ≤ a), intervalCoverWeight P w x) =
      separatedWeight (P.filter (· ≤ a)) w := by
  exact sum_prefix_differences_le (fun Q => separatedWeight Q w)
    (separatedWeight_empty w) P a

private theorem separatedWeight_prefix_step (P : Finset ℝ) (w : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ P) :
    w x + separatedWeight (P.filter (· ≤ x - 1)) w ≤
      separatedWeight (P.filter (· ≤ x)) w := by
  classical
  obtain ⟨S, hSP, hS, heq⟩ := separatedWeight_attained (P.filter (· ≤ x - 1)) w
  have hxS : x ∉ S := by
    intro h
    have := (Finset.mem_filter.mp (hSP h)).2
    linarith
  have hsubset : insert x S ⊆ P.filter (· ≤ x) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩
    · obtain ⟨hyP, hyle⟩ := Finset.mem_filter.mp (hSP hy)
      exact Finset.mem_filter.mpr ⟨hyP, by linarith⟩
  have hsep : OneSeparated (insert x S) := by
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with hyx | hyS
    · rcases Finset.mem_insert.mp hz with hzx | hzS
      · exact (hyz (hyx.trans hzx.symm)).elim
      · have hzx := (Finset.mem_filter.mp (hSP hzS)).2
        rw [hyx, abs_of_nonneg (by linarith : 0 ≤ x - z)]
        linarith
    · rcases Finset.mem_insert.mp hz with hzx | hzS
      · have hyx := (Finset.mem_filter.mp (hSP hyS)).2
        rw [hzx, abs_of_nonpos (by linarith : y - x ≤ 0)]
        linarith
      · exact hS hyS hzS hyz
  simpa [Finset.sum_insert hxS, ← heq] using le_separatedWeight w hsubset hsep

theorem intervalCoverWeight_covers (P : Finset ℝ) (w : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ P) :
    w x ≤ ∑ y ∈ P, if y ≤ x ∧ x < y + 1 then intervalCoverWeight P w y else 0 := by
  classical
  have hsplit :
      (∑ y ∈ P.filter (· ≤ x), intervalCoverWeight P w y) =
      (∑ y ∈ P.filter (· ≤ x - 1), intervalCoverWeight P w y) +
      ∑ y ∈ P, if y ≤ x ∧ x < y + 1 then intervalCoverWeight P w y else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ≤ x - 1
    · have hyx : y ≤ x := by linarith
      have hfalse : ¬ x < y + 1 := by linarith
      simp [hy, hyx, hfalse]
    · by_cases hyx : y ≤ x
      · have htrue : x < y + 1 := by linarith
        simp [hy, hyx, htrue]
      · simp [hy, hyx]
  rw [sum_intervalCoverWeight_prefix, sum_intervalCoverWeight_prefix] at hsplit
  have := separatedWeight_prefix_step P w hx
  linarith

end LinftySVP.Geometry
