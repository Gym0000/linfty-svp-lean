import LinftySVP.Layered.Proofs.ListWords
import LinftySVP.Layered.Proofs.LeafProposalBound

/-! Word bounds for the length header and coordinates of a successful Build return. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Model FasterSVP.GDD26 Preprocessing

open private node_ctx mesh_den_eq meshDen_bits magExp list_budget EntryOk leaf_entries merge_entries
  from LinftySVP.Layered.Proofs.ListWords

/-- Reachable offsets and list entries for this grid share this denominator multiple. -/
private def listDen {n : ℕ} (d : GridData n) : ℕ :=
  d.delta.den * denLcm d.gamma.basis

private theorem listDen_pos {n : ℕ} (d : GridData n) : 0 < listDen d :=
  Nat.mul_pos d.delta.den_pos (denLcm_pos d.gamma.basis)

private theorem node_denominator {r : Reduction} {a : Input} {d : GridData a.n}
    {k : ℕ} {c : Vec a.n} (hn : NodeAt r a d k c) :
    ∀ i, (c i).den ∣ listDen d := by
  obtain ⟨ell, g, A, md, _, _, _, rfl, _, _, hp, _, rfl, _, _, hc⟩ := node_ctx r a hn
  change ∀ i, (c i).den ∣ (mesh a.B g.p ell).den * denLcm A
  rw [mesh_den_eq a g.p ell hp]
  exact hc

/-- The encoding bound leaves room for the sum of two coordinate magnitudes. -/
private theorem list_width_bounds (a : Input) {ell : ℚ}
    (he : ell ∈ scaleGrid a.B a.valid.1) (j : ℕ) (hj : j ≤ treeDepth a.n) :
    0 ≤ (rationalWidth a.n ell j : ℝ) ∧
      (rationalWidth a.n ell j : ℝ) ≤ (2 : ℝ) ^ magExp a / 2 := by
  let R := rationalWidth a.n ell j
  have hpos : 0 < R := LeafProposalBound.leaf_width_pos
    (scaleGrid_positive a.B a.valid.1 a.valid.2 he) j
  have hnonneg : (0 : ℝ) ≤ R := by exact_mod_cast hpos.le
  refine ⟨hnonneg, ?_⟩
  have henc : (encRat R).length ≤ magExp a :=
    rationalWidth_candidate_encoding a.B a.valid.1 ell he j ((treeDepth_eq a.n) ▸ hj)
  rw [Encoding.encRat_length] at henc
  have hden : (1 : ℝ) ≤ R.den := by exact_mod_cast R.den_pos
  have hnum : (R : ℝ) * (R.den : ℝ) = (R.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num R
  have hR : (R : ℝ) ≤ (R.num.natAbs : ℝ) := by
    calc
      (R : ℝ) ≤ (R : ℝ) * (R.den : ℝ) := le_mul_of_one_le_right hnonneg hden
      _ = (R.num : ℝ) := hnum
      _ ≤ (R.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
  have hsize : (R.num.natAbs : ℝ) ≤ (2 : ℝ) ^ R.num.natAbs.size := by
    exact_mod_cast (Nat.lt_size_self R.num.natAbs).le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    (R : ℝ) * 2 ≤ (2 : ℝ) ^ R.num.natAbs.size * 2 :=
      mul_le_mul_of_nonneg_right (hR.trans hsize) (by norm_num)
    _ = (2 : ℝ) ^ (R.num.natAbs.size + 1) := (pow_succ _ _).symm
    _ ≤ (2 : ℝ) ^ magExp a := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem list_context {r : Reduction} (spec : ReductionSpec r) {a : Input}
    {d : GridData a.n} {k : ℕ} {c : Vec a.n} (hn : NodeAt r a d k c) :
    (∀ j ≤ treeDepth a.n, 0 ≤ (rationalWidth a.n d.ell j : ℝ) ∧
      (rationalWidth a.n d.ell j : ℝ) ≤ (2 : ℝ) ^ magExp a / 2) ∧
      magExp a + (listDen d).size ≤ payloadBits a := by
  obtain ⟨ell, g, A, md, _, he, hg, rfl, hsel, hvalid, hp, _, rfl, _, _, _⟩ := node_ctx r a hn
  constructor
  · exact list_width_bounds a he
  · have hpAt : PrimeAt a ell g.p := by
      obtain ⟨p, hpAt, hgen⟩ := hg
      rwa [gamma_prime_tag hgen]
    obtain ⟨D, hD, hsize, hdiv⟩ := C5.reachable_denominator a ell he g hg
    have hdl : (denLcm A).size ≤ a.S + primeBits a + 1 := by
      rw [denLcm_eq_of_sameLattice (hsel ▸ (spec g.basis hvalid).1)]
      exact (Nat.size_le_size (Nat.le_of_dvd hD hdiv)).trans hsize
    change magExp a + ((mesh a.B g.p ell).den * denLcm A).size ≤ payloadBits a
    rw [mesh_den_eq a g.p ell hp]
    exact list_budget a A _ (meshDen_bits a g.p ell he hpAt hp) hdl

/-- Follow the shared offset and both successful child returns in the actual Build. -/
private theorem build_entries {r : Reduction} {a : Input} {d : GridData a.n} {M : ℝ}
    (widths : ∀ j ≤ treeDepth a.n, 0 ≤ (rationalWidth a.n d.ell j : ℝ) ∧
      (rationalWidth a.n d.ell j : ℝ) ≤ M)
    {k : ℕ} {c : Vec a.n} (hn : NodeAt r a d k c) (xs : List (Vec a.n))
    (hxs : Except.ok xs ∈ (build a.S d k c).value.support) :
    xs.length ≤ Lcap a.n ∧ ∀ v ∈ xs, EntryOk (listDen d) M v := by
  induction k generalizing c xs with
  | zero =>
    rw [build, Comp.value_pay] at hxs
    obtain ⟨hR, hRM⟩ := widths (treeDepth a.n) le_rfl
    exact leaf_entries a.S d c (listDen d) M (Nat.dvd_mul_right _ _)
      (node_denominator hn) (Nat.dvd_mul_left _ _) hR hRM xs hxs
  | succ k ih =>
    rw [build, Comp.value_pay] at hxs
    obtain ⟨offset, hoffset, hafter⟩ := andThen_ok hxs
    obtain ⟨left, hleft, hafter⟩ := andThen_ok hafter
    obtain ⟨right, hright, hmerge⟩ := andThen_ok hafter
    let j := treeDepth a.n - (k + 1)
    obtain ⟨hR, hRM⟩ := widths j (Nat.sub_le _ _)
    exact merge_entries a.S d j left right (listDen d) M hR hRM
      (ih (hn.left hoffset) left hleft).2 (ih (hn.right hoffset) right hright).2 xs hmerge

/-- Convert the common-denominator and magnitude estimates to the two words per coordinate. -/
private theorem entry_words (a : Input) {D b : ℕ} (hD : 0 < D)
    (hbudget : b + D.size ≤ payloadBits a) {v : Vec a.n}
    (hv : EntryOk D ((2 : ℝ) ^ b) v) : WordBound a (wordsV v) := by
  intro z hz
  have hin : ∃ i, z ∈ wordsQ (v i) := by
    simpa [wordsV, List.mem_flatten, List.mem_ofFn] using hz
  obtain ⟨i, hi⟩ := hin
  have hden := Nat.le_of_dvd hD (hv.1 i)
  simp only [wordsQ, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl
  · have hnum : ((v i).num : ℝ) = (v i : ℝ) * (v i).den := by
      exact_mod_cast (Rat.mul_den_eq_num (v i)).symm
    have hlt : ((v i).num.natAbs : ℝ) < (2 : ℝ) ^ (b + D.size) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hnum, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (v i).den : (0 : ℝ) ≤ (v i).den), pow_add]
      calc
        |(v i : ℝ)| * (v i).den ≤ (2 : ℝ) ^ b * D :=
          mul_le_mul (hv.2 i) (Nat.cast_le.mpr hden) (Nat.cast_nonneg _) (by positivity)
        _ < (2 : ℝ) ^ b * (2 : ℝ) ^ D.size :=
          mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_size_self D) (by positivity)
    exact (Nat.size_le.mpr (by exact_mod_cast hlt)).trans hbudget
  · change (v i).den.size ≤ payloadBits a
    exact (Nat.size_le_size hden).trans ((Nat.le_add_left _ _).trans hbudget)

private theorem length_word (a : Input) {len : ℕ} (hlen : len ≤ Lcap a.n) :
    bits (len : ℤ) ≤ payloadBits a := by
  change len.size ≤ payloadBits a
  have hcap := Implementation.ClosureThreshold.Lmax_bits a.n
  have hh : h a.n ≤ hMajor a.n := h_polynomial a.n
  have hprime : 10 * h a.n + 2 * a.n + 3 ≤ primeBits a := by unfold primeBits; omega
  exact (Nat.size_le_size hlen).trans (hcap.trans (hprime.trans (by unfold payloadBits; omega)))

theorem listWordsBound_holds : ForReductions fun r => NodeWordsBound r → ListWordsBound r := by
  intro r spec _ a d k c hn xs hxs z hz
  obtain ⟨widths, hbudget⟩ := list_context spec hn
  obtain ⟨hlen, hentries⟩ := build_entries widths hn xs hxs
  rcases List.mem_cons.mp hz with rfl | hz
  · exact length_word a hlen
  · obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hden, hmag⟩ := hentries v hv
    have hhalf : (2 : ℝ) ^ magExp a / 2 ≤ (2 : ℝ) ^ magExp a :=
      div_le_self (by positivity) (by norm_num)
    exact entry_words a (listDen_pos d) hbudget ⟨hden, fun i => (hmag i).trans hhalf⟩ z hz

end LinftySVP.Layered.Main
