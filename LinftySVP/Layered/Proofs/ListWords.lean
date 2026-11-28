import LinftySVP.Layered.Main.Obligations
import LinftySVP.Layered.Proofs.C5.Words
import LinftySVP.Preprocessing.BasisEncoding

/-! The word bound for the occurrence lists of the DFS.

Every list the tree can return is a list of cell representatives: a leaf
proposal is a cell representative of the reduced basis, and a merge only keeps
a difference that lies in the cube of the level width.  Both have denominators
dividing the mesh denominator of the run times the common denominator of the
reduced basis, and both are bounded by the root width.  The list length is
bounded by the list cap.  All three fit the public payload width. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Model Superlattice FasterSVP.GDD26 Preprocessing
open scoped Classical

/-! ### The mesh denominator of the run -/

/-- The denominator of the common mesh actually used at the given scale. -/
private def meshDen (a : Input) (p : ℕ) (ell : ℚ) : ℕ :=
  Implementation.meshDenominator a.B p ell
    (fun j : Fin (Algorithm.depth a.n + 1) => Algorithm.rationalWidth a.n ell j)

private theorem mesh_eq_inv (a : Input) (p : ℕ) (ell : ℚ) :
    mesh a.B p ell = (meshDen a p ell : ℚ)⁻¹ := by
  show Implementation.scheduledMesh a.B p ell = _
  have h : Implementation.scheduledMesh a.B p ell = Implementation.commonMesh a.B p ell
      (fun j : Fin (Algorithm.depth a.n + 1) => Algorithm.rationalWidth a.n ell j) :=
    Implementation.scheduledMesh_eq_commonMesh a.B p ell
  rw [h, Implementation.commonMesh]
  rfl

private theorem meshDen_pos' (a : Input) (p : ℕ) (ell : ℚ) (hp : 0 < p) :
    0 < meshDen a p ell := by
  have := Implementation.meshDenominator_pos a.B p ell
    (fun j : Fin (Algorithm.depth a.n + 1) => Algorithm.rationalWidth a.n ell j)
    a.valid.1 hp
  exact this

private theorem mesh_den_eq (a : Input) (p : ℕ) (ell : ℚ) (hp : 0 < p) :
    (mesh a.B p ell).den = meshDen a p ell := by
  rw [mesh_eq_inv, Rat.inv_natCast_den_of_pos (meshDen_pos' a p ell hp)]

private theorem meshDen_bits (a : Input) (p : ℕ) (ell : ℚ)
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p) (hp0 : 0 < p) :
    (meshDen a p ell).size ≤ meshBits a := by
  have h := Implementation.scheduledMesh_candidate_denominator_size a.B p a.valid.1 hp0 ell he
  have h2 : meshDen a p ell = Implementation.meshDenominator a.B p ell
      (fun j : Fin (Algorithm.depth a.n + 1) => Algorithm.rationalWidth a.n ell j) := rfl
  rw [← h2] at h
  have hp' := prime_bits a he hp
  have hS : size a.B = a.S := rfl
  unfold Implementation.scheduledMeshEncodingBound at h
  unfold meshBits
  exact h.trans (by omega)

private theorem gridData_gamma {n : ℕ} (g : Gamma n) (ell : ℚ) (m : ℚ) :
    (⟨g, ell, m⟩ : GridData n).gamma = g := rfl

private theorem gridData_delta {n : ℕ} (g : Gamma n) (ell : ℚ) (m : ℚ) :
    (⟨g, ell, m⟩ : GridData n).delta = m := rfl

/-! ### Denominators of a cell representative -/

private theorem reduceCoset_den_dvd {n : ℕ} (A : RationalBasis n) (E : ℕ) (w : Vec n)
    (hw : ∀ i, (w i).den ∣ E) (hE : denLcm A ∣ E) :
    ∀ i, (reduceCoset A w i).den ∣ E := by
  intro i
  have hmem : A.mulVec (fun j => ((⌊(rationalInverse A).mulVec w j⌋ : ℤ) : ℚ))
      ∈ latticeSubgroup A := by
    refine ⟨fun j => ⌊(rationalInverse A).mulVec w j⌋, ?_⟩
    symm
    exact latticeMap_apply A _
  have hlat : (A.mulVec (fun j => ((⌊(rationalInverse A).mulVec w j⌋ : ℤ) : ℚ)) i).den
      ∣ denLcm A := entry_den_dvd_of_mem_lattice A hmem i
  have hsub : (reduceCoset A w i).den
      ∣ lcm (w i).den (A.mulVec (fun j => ((⌊(rationalInverse A).mulVec w j⌋ : ℤ) : ℚ)) i).den :=
    Rat.sub_den_dvd_lcm _ _
  exact hsub.trans (Nat.lcm_dvd (hw i) (hlat.trans hE))

private theorem update_basis {n : ℕ} (g₀ : Gamma n) (A : RationalBasis n) :
    ({g₀ with basis := A} : Gamma n).basis = A := rfl

/-! ### Half-open cell representatives of the reduced basis -/

/-- The output of the shift is a reduced offset of the grid basis. -/
private theorem shift_output {n : ℕ} (S : ℕ) (d : GridData n) {v : Vec n}
    (h : Except.ok v ∈ (shift S d).value.support) :
    ∃ x : ℕ, v = reduceCoset d.gamma.basis (fun i => d.delta * digit (period d) x i.val) := by
  obtain ⟨x, _, hv⟩ := andThen_ok h
  simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at hv
  exact ⟨x, hv⟩

/-! ### The context of a reachable node -/

private def CtxOk (r : Reduction) (a : Input) (d : GridData a.n) (c : Vec a.n) : Prop :=
  ∃ (ell : ℚ) (g₀ : Gamma a.n) (A : RationalBasis a.n) (md : ℕ) (w : Vec a.n),
    ell ∈ scaleGrid a.B a.valid.1 ∧
    GammaAt a ell g₀ ∧
    d = ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩ ∧
    A = r.select g₀.basis ∧
    ValidInput g₀.basis ∧
    0 < g₀.p ∧
    (Superlattice.exactColumnRadius A : ℚ) ≤ fmax a.n ell ∧
    md = meshDen a g₀.p ell ∧
    c = reduceCoset A w ∧
    (∀ i, (w i).den ∣ md * denLcm A) ∧
    (∀ i, (c i).den ∣ md * denLcm A)

private theorem node_ctx (r : Reduction) (a : Input)
    {d : GridData a.n} {k : ℕ} {c : Vec a.n} (h : NodeAt r a d k c) : CtxOk r a d c := by
  induction h with
  | @root ell z he hr =>
    obtain ⟨g, ⟨g₀, ⟨p, hp, hg⟩, hred⟩, hz⟩ := hr
    obtain ⟨A, hA, rfl, hpass⟩ := reduced_return hred
    have hvalid : ValidInput g₀.basis := by
      by_cases hv : ValidInput g₀.basis
      · exact hv
      · simp [reduced, hv, costed_value] at hA
    have hsel : A = r.select g₀.basis := by
      simpa only [reduced, ite_eq_left hvalid, costed_value, PMF.mem_support_pure_iff,
        Option.some.injEq] using hA
    have hp2 : 2 ≤ p := (primeSearchLower_ge_two a.B ell).trans (primeLoop_range _ _ _ _ _ p hp).1
    have hgp : 0 < g₀.p := by rw [gamma_prime_tag hg]; omega
    obtain ⟨hd, hz'⟩ := root_return hz
    obtain ⟨x, hzx⟩ := shift_output (inputSize a.B) d hz'
    have hzx' : z = reduceCoset A (fun i => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val) := by
      rw [hd, gridData_gamma, update_basis, gridData_delta] at hzx
      exact hzx
    have hwd : ∀ i : Fin a.n, (mesh a.B g₀.p ell
        * (digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ)).den
        ∣ meshDen a g₀.p ell := by
      intro i
      have hmul := Rat.mul_den_dvd (mesh a.B g₀.p ell)
        ((digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ))
      have hden : (mesh a.B g₀.p ell).den = meshDen a g₀.p ell := by
        rw [mesh_den_eq _ _ _ hgp]
      rw [hden] at hmul
      simpa only [Rat.den_natCast, mul_one] using hmul
    have hE : denLcm A ∣ meshDen a g₀.p ell * denLcm A :=
      Nat.dvd_mul_left (denLcm A) (meshDen a g₀.p ell)
    refine ⟨ell, g₀, A, meshDen a g₀.p ell,
      (fun i => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val),
      he, ⟨p, hp, hg⟩, hd, hsel, hvalid, hgp, hpass, rfl, hzx',
      (fun i => Nat.dvd_trans (hwd i) (Nat.dvd_mul_right (meshDen a g₀.p ell) (denLcm A))), ?_⟩
    intro i
    rw [hzx']
    exact reduceCoset_den_dvd A (meshDen a g₀.p ell * denLcm A)
      (fun j => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x j.val)
      (fun j => Nat.dvd_trans (hwd j)
        (Nat.dvd_mul_right (meshDen a g₀.p ell) (denLcm A))) hE i
  | @left k c v hpar hv ih =>
    obtain ⟨ell, g₀, A, md, w, hscale, hgamma, hd, hsel, hvalid, hgp, hpass, hmd, hc, hden,
      hdenc⟩ := ih
    rw [hd] at hv
    obtain ⟨x, hvx⟩ := shift_output a.S ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩ hv
    have hvx' : v = reduceCoset A (fun i => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val) := by
      rw [gridData_gamma, update_basis, gridData_delta] at hvx
      exact hvx
    have hwd : ∀ i : Fin a.n, (mesh a.B g₀.p ell
        * (digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ)).den ∣ md := by
      intro i
      have hmul := Rat.mul_den_dvd (mesh a.B g₀.p ell)
        ((digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ))
      have hden : (mesh a.B g₀.p ell).den = md := by
        rw [mesh_den_eq _ _ _ hgp, hmd]
      rw [hden] at hmul
      simpa only [Rat.den_natCast, mul_one] using hmul
    refine ⟨ell, g₀, A, md,
      (fun i => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val),
      hscale, hgamma, hd, hsel, hvalid, hgp, hpass, hmd, hvx',
      (fun i => Nat.dvd_trans (hwd i) (Nat.dvd_mul_right md (denLcm A))), ?_⟩
    intro i
    rw [hvx']
    exact reduceCoset_den_dvd A (md * denLcm A)
      (fun j => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x j.val)
      (fun j => Nat.dvd_trans (hwd j)
        (Nat.dvd_mul_right md (denLcm A))) (Nat.dvd_mul_left (denLcm A) md) i
  | @right k c v hpar hv ih =>
    obtain ⟨ell, g₀, A, md, w, hscale, hgamma, hd, hsel, hvalid, hgp, hpass, hmd, hc, hden,
      hdenc⟩ := ih
    rw [hd] at hv
    obtain ⟨x, hvx⟩ := shift_output a.S ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩ hv
    have hvx' : v = reduceCoset A (fun i => mesh a.B g₀.p ell
        * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val) := by
      rw [gridData_gamma, update_basis, gridData_delta] at hvx
      exact hvx
    have hE : denLcm A ∣ md * denLcm A := Nat.dvd_mul_left (denLcm A) md
    have hwd : ∀ i : Fin a.n, (mesh a.B g₀.p ell
        * (digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ)).den ∣ md := by
      intro i
      have hmul := Rat.mul_den_dvd (mesh a.B g₀.p ell)
        ((digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x i.val : ℚ))
      have hden : (mesh a.B g₀.p ell).den = md := by
        rw [mesh_den_eq _ _ _ hgp, hmd]
      rw [hden] at hmul
      simpa only [Rat.den_natCast, mul_one] using hmul
    have hdenv : ∀ i : Fin a.n, (v i).den ∣ md * denLcm A := by
      intro i
      rw [hvx']
      exact reduceCoset_den_dvd A (md * denLcm A)
        (fun j => mesh a.B g₀.p ell
          * digit (period ⟨{g₀ with basis := A}, ell, mesh a.B g₀.p ell⟩) x j.val)
        (fun j => Nat.dvd_trans (hwd j)
          (Nat.dvd_mul_right md (denLcm A))) hE i
    have hdensub : ∀ i : Fin a.n, ((v - c) i).den ∣ md * denLcm A := by
      intro i
      have h := Rat.sub_den_dvd_lcm (v i) (c i)
      exact h.trans (Nat.lcm_dvd (hdenv i) (hdenc i))
    refine ⟨ell, g₀, A, md, v - c, hscale, hgamma, hd, hsel, hvalid, hgp, hpass, hmd, ?_,
      hdensub, ?_⟩
    · rw [hd, gridData_gamma, update_basis]
    · intro i
      rw [hd, gridData_gamma, update_basis]
      exact reduceCoset_den_dvd A (md * denLcm A) (v - c) hdensub hE i

/-! ### The public magnitudes -/

/-- The public exponent that bounds the magnitude of every list entry: a kept
proposal lies in the cube of the level width, and a kept difference lies in the
cube of the merge width. -/
private def magExp (a : Input) : ℕ :=
  4 * a.n ^ 3 + 19 + 23 * (304 * (a.n + 1) ^ 6) + candidateEncodingBound a.B

/-! ### The public width budget -/

private theorem list_budget (a : Input) (A : RationalBasis a.n) (md : ℕ)
    (hmd : md.size ≤ meshBits a) (hdl : (denLcm A).size ≤ a.S + primeBits a + 1) :
    magExp a + (md * denLcm A).size ≤ payloadBits a := by
  have hS : size a.B = a.S := rfl
  have hmul : (md * denLcm A).size ≤ md.size + (denLcm A).size := Encoding.natSize_mul_le md _
  have h1 : magExp a + (md * denLcm A).size ≤
      magExp a + meshBits a + a.S + primeBits a + 1 := by omega
  have hCE : candidateEncodingBound a.B = 2 * a.n + 312 * a.S ^ 4 + 14
      + 54 * (a.n + a.S + 1) ^ 7 * (4 * a.n ^ 3 + 12) := by
    unfold candidateEncodingBound
    rw [hS]
  have hW : Implementation.ClosureThreshold.width a.n a.S
      = 10^7 * (a.n + a.S + 1) ^ 6 := by
    unfold Implementation.ClosureThreshold.width
    rfl
  have hB : bootstrapBits a.n a.S = a.n + a.S
      + Implementation.ClosureThreshold.width a.n a.S + scaleCountBound a.n a.S
      + candidateEncodingBound a.B := by
    unfold bootstrapBits
    rw [hCE]
  have h2 : magExp a + a.S + 1 ≤
      bootstrapBits a.n a.S + (6 * a.S + 7) + 10^20 * (a.n + a.S + 2) ^ 256 := by
    rw [hB]
    unfold magExp
    have h3 : 23 * (304 * (a.n + 1) ^ 6) + 4 * a.n ^ 3 + 19
        ≤ 10^7 * (a.n + a.S + 1) ^ 6 := by
      have h4 : (a.n + 1) ^ 6 ≤ (a.n + a.S + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h5 : a.n ^ 3 ≤ (a.n + 1) ^ 6 := by
        calc a.n ^ 3 ≤ (a.n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ ≤ (a.n + 1) ^ 6 :=
            pow_le_pow_right₀ (a := (a.n + 1 : ℕ)) (m := 3) (n := 6) (by omega) (by omega)
      have h6 : 23 * (304 * (a.n + 1) ^ 6) ≤ 10^7 * (a.n + 1) ^ 6 := by
        calc 23 * (304 * (a.n + 1) ^ 6) = 6992 * (a.n + 1) ^ 6 := by ring
          _ ≤ 10^7 * (a.n + 1) ^ 6 := by omega
      have h7 : 4 * a.n ^ 3 + 19 ≤ 10^7 * (a.n + 1) ^ 6 := by
        have h8 : 1 ≤ (a.n + 1) ^ 6 := Nat.one_le_pow 6 (a.n + 1) (by omega)
        calc 4 * a.n ^ 3 + 19 ≤ 4 * (a.n + 1) ^ 6 + 19 := by omega
          _ ≤ 10^7 * (a.n + 1) ^ 6 := by omega
      have h9 : 10^7 * (a.n + 1) ^ 6 ≤ 10^7 * (a.n + a.S + 1) ^ 6 :=
        Nat.mul_le_mul_left 10000000 h4
      omega
    rw [hCE, hW]
    omega
  unfold payloadBits
  omega

/-! ### The entries of a returned list -/

/-- A list entry carries the run's common denominator and the public
magnitude of the level width. -/
private def EntryOk {n : ℕ} (D : ℕ) (M : ℝ) (v : Vec n) : Prop :=
  (∀ i, (v i).den ∣ D) ∧ (∀ i, abs (v i : ℝ) ≤ M)

/-- The half-open cell bound of the leaf sampler. -/
private def leafB (n : ℕ) (d : GridData n) : ℤ :=
  ⌈(rationalWidth n d.ell (treeDepth n) + fmax n d.ell)/d.delta⌉

/-- The sampled offset of a leaf. -/
private def leafX {n : ℕ} (d : GridData n) (a : ℕ) : Vec n :=
  fun i => d.delta * ((digit (2 * leafB n d).toNat a i.val : ℤ) - leafB n d)

/-- The proposal of a leaf: a cell representative of the reduced basis. -/
private def leafY {n : ℕ} (d : GridData n) (c : Vec n) (a : ℕ) : Vec n :=
  leafX d a - reduceCoset d.gamma.basis (leafX d a - c)

private theorem mul_sub_den {n : ℕ} (d : GridData n) (x y : ℤ) :
    (d.delta * ((x : ℚ) - (y : ℚ))).den ∣ (d.delta : ℚ).den := by
  have h := Rat.mul_den_dvd (d.delta : ℚ) ((x : ℚ) - (y : ℚ))
  have h2 : ((x : ℚ) - (y : ℚ)).den = 1 := by
    rw [show ((x : ℚ) - (y : ℚ)) = ((x - y : ℤ) : ℚ) by push_cast; rfl, Rat.den_intCast]
  rw [h2] at h
  simpa using h

/-- A proposal of the leaf is a cell representative of the reduced basis, so
its denominators divide the run's common denominator. -/
private theorem leafY_den {n : ℕ} (d : GridData n) (c : Vec n) (a : ℕ) (D : ℕ)
    (hdelta : (d.delta : ℚ).den ∣ D) (hc : ∀ i, (c i).den ∣ D)
    (hdl : denLcm d.gamma.basis ∣ D) :
    ∀ i, (leafY d c a i).den ∣ D := by
  intro i
  have hx : ∀ j, (leafX d a j).den ∣ D := by
    intro j
    have h1 : (leafX d a j : ℚ)
        = d.delta * (((digit (2 * leafB n d).toNat a j.val : ℤ) : ℚ) - (leafB n d : ℚ)) := by
      unfold leafX
      rfl
    rw [h1]
    exact Nat.dvd_trans (mul_sub_den d _ _) hdelta
  have hxc : ∀ j, ((leafX d a - c) j).den ∣ D := by
    intro j
    have h := Rat.sub_den_dvd_lcm (leafX d a j) (c j)
    exact h.trans (Nat.lcm_dvd (hx j) (hc j))
  have hred : (reduceCoset d.gamma.basis (leafX d a - c) i).den ∣ D :=
    reduceCoset_den_dvd d.gamma.basis D (leafX d a - c) hxc hdl i
  have h := Rat.sub_den_dvd_lcm (leafX d a i) (reduceCoset d.gamma.basis (leafX d a - c) i)
  exact h.trans (Nat.lcm_dvd (hx i) hred)

/-- A kept proposal lies in the cube of the level width. -/
private theorem leafY_abs {n : ℕ} (d : GridData n) (c : Vec n) (a : ℕ)
    (hR : 0 ≤ (rationalWidth n d.ell (treeDepth n) : ℝ))
    (hcube : leafY d c a ∈ cube (rationalWidth n d.ell (treeDepth n))) :
    ∀ i, abs (leafY d c a i : ℝ) ≤ rationalWidth n d.ell (treeDepth n) := by
  intro i
  have h1R : -(rationalWidth n d.ell (treeDepth n) : ℝ) ≤ (leafY d c a i : ℝ) ∧
      (leafY d c a i : ℝ) < (rationalWidth n d.ell (treeDepth n) : ℝ) := by
    exact_mod_cast ((mem_cube.mp hcube) i)
  rw [abs_le]
  constructor <;> linarith

/-- The list guard of the leaf keeps the length at the list cap. -/
private theorem appendBelow_ok {α : Type} {cap : ℕ} {xs : List α} {v : α} {ys : List α}
    (h : appendBelow cap xs v = .ok ys) : ys = v :: xs ∧ xs.length < cap := by
  by_cases hlt : xs.length < cap
  · have h1 : appendBelow cap xs v = .ok (v :: xs) := by
      simp [appendBelow, guardList, hlt, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [h1] at h
    cases h
    exact ⟨rfl, hlt⟩
  · have h1 : appendBelow cap xs v = .error .list := by
      simp [appendBelow, guardList, hlt, Bind.bind, Except.bind]
    rw [h1] at h
    cases h

/-- One leaf step returns the old list or the old list with one proposal. -/
private theorem leafStep_entries {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (xs : List (Vec n)) (D : ℕ) (M : ℝ)
    (hdelta : (d.delta : ℚ).den ∣ D) (hc : ∀ i, (c i).den ∣ D)
    (hdl : denLcm d.gamma.basis ∣ D)
    (hR : 0 ≤ (rationalWidth n d.ell (treeDepth n) : ℝ))
    (hRM : (rationalWidth n d.ell (treeDepth n) : ℝ) ≤ M)
    (hxs : ∀ v ∈ xs, EntryOk D M v) :
    ∀ ys, Except.ok ys ∈ (leafStep S d c xs).value.support →
      ys.length ≤ max xs.length (Lcap n) ∧ ∀ v ∈ ys, EntryOk D M v := by
  intro ys hys
  rw [leafStep] at hys
  obtain ⟨a, _, hrest⟩ := andThen_ok hys
  have hrest' : Except.ok ys ∈ (Comp.pay (overhead n S)
      (if leafY d c a ∈ cube (rationalWidth n d.ell (treeDepth n))
        then andThen (bernoulli (proposals d / (⌈proposals d⌉₊ : ℕ)) (attempts n S)) fun keep =>
          costed (overhead n S) (if keep then appendEntry xs (leafY d c a) else .ok xs)
        else Comp.pure (.ok xs))).value.support := by
    unfold leafY leafX leafB
    exact hrest
  rw [Comp.value_pay] at hrest'
  by_cases hcube : leafY d c a ∈ cube (rationalWidth n d.ell (treeDepth n))
  · rw [if_pos hcube] at hrest'
    obtain ⟨keep, _, hkeep⟩ := andThen_ok hrest'
    by_cases hk : keep
    · have h1 : (Except.ok ys : Answer (List (Vec n))) = appendEntry xs (leafY d c a) := by
        have h2 := hkeep
        simp only [costed_value, PMF.mem_support_pure_iff] at h2
        rw [if_pos hk] at h2
        exact h2
      obtain ⟨hys', hlt⟩ := appendBelow_ok h1.symm
      have hyden : ∀ i, (leafY d c a i).den ∣ D :=
        leafY_den d c a D hdelta hc hdl
      have hyabs : ∀ i, abs (leafY d c a i : ℝ) ≤ M := by
        intro i
        exact (leafY_abs d c a hR hcube i).trans hRM
      refine ⟨by rw [hys']; simp only [List.length_cons]; omega, ?_⟩
      intro v hv
      rw [hys'] at hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨hyden, hyabs⟩
      · exact hxs v hv
    · have h1 : (Except.ok ys : Answer (List (Vec n))) = .ok xs := by
        have h2 := hkeep
        simp only [costed_value, PMF.mem_support_pure_iff] at h2
        rw [if_neg hk] at h2
        exact h2
      have hys' : ys = xs := by
        cases h1
        rfl
      refine ⟨by rw [hys']; omega, ?_⟩
      intro v hv
      rw [hys'] at hv
      exact hxs v hv
  · rw [if_neg hcube] at hrest'
    have h1 : (Except.ok ys : Answer (List (Vec n))) = .ok xs := by
      simp only [Comp.value_pure, PMF.mem_support_pure_iff] at hrest'
      exact hrest'
    have hys' : ys = xs := by
      cases h1
      rfl
    refine ⟨by rw [hys']; omega, ?_⟩
    intro v hv
    rw [hys'] at hv
    exact hxs v hv

/-- The leaf of a node returns a list at the cap, with cell representatives. -/
private theorem leaf_entries {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (D : ℕ) (M : ℝ)
    (hdelta : (d.delta : ℚ).den ∣ D) (hc : ∀ i, (c i).den ∣ D)
    (hdl : denLcm d.gamma.basis ∣ D)
    (hR : 0 ≤ (rationalWidth n d.ell (treeDepth n) : ℝ))
    (hRM : (rationalWidth n d.ell (treeDepth n) : ℝ) ≤ M) :
    ∀ xs, Except.ok xs ∈ (leaf S d c).value.support →
      xs.length ≤ Lcap n ∧ ∀ v ∈ xs, EntryOk D M v := by
  intro xs hxs
  let loop : ℕ → Comp (Answer (List (Vec n))) :=
    Nat.rec (costed 3 (.ok [])) (fun _ acc => andThen acc (leafStep S d c))
  have hloop : ∀ (t : ℕ) (ys : List (Vec n)), Except.ok ys ∈ (loop t).value.support →
      ys.length ≤ Lcap n ∧ ∀ v ∈ ys, EntryOk D M v := by
    intro t
    induction t with
    | zero =>
      intro ys hys
      have h1 : (Except.ok ys : Answer (List (Vec n))) = .ok ([] : List (Vec n)) := by
        have h2 : Except.ok ys ∈ (PMF.pure ((Except.ok ([] : List (Vec n))) : Answer (List (Vec n)))).support := by
          simpa only [loop, Nat.rec_zero, costed_value] using hys
        exact (PMF.mem_support_pure_iff _ _).mp h2
      cases h1
      exact ⟨by simp, by intro v hv; simp at hv⟩
    | succ t ih =>
      intro ys hys
      obtain ⟨xs0, hxs0, hrest⟩ := andThen_ok hys
      obtain ⟨hlen0, hent0⟩ := ih xs0 hxs0
      obtain ⟨hlen1, hent1⟩ :=
        leafStep_entries S d c xs0 D M hdelta hc hdl hR hRM hent0 ys hrest
      refine ⟨by omega, hent1⟩
  rw [leaf] at hxs
  rw [value_mapC] at hxs
  obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hxs
  cases o with
  | error i =>
    have h1 : (Except.error i).map List.reverse = (Except.error i : Answer (List (Vec n))) :=
      Except.map_error List.reverse i
    rw [h1] at he
    cases he
  | ok ys =>
    have h1 : (Except.ok ys).map List.reverse = (Except.ok ys.reverse : Answer (List (Vec n))) :=
      Except.map_ok List.reverse ys
    rw [h1] at he
    have h2 : ys.reverse = xs := Except.ok.inj he
    obtain ⟨hlen, hent⟩ := hloop _ _ ho
    refine ⟨by rw [← h2]; simp only [List.length_reverse]; exact hlen, ?_⟩
    intro v hv
    have hv' : v ∈ ys := by
      rw [← h2] at hv
      exact List.mem_reverse.mp hv
    exact hent v hv'

/-! ### The merge of two subtree lists -/

/-- The pairs of a merge: the occurrence pairs of the two lists. -/
private def mergePairs {n : ℕ} (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    List (Vec n × Vec n) :=
  (Search.InternalWork.candidatePairIds (Moments.OccurrenceList.ofList xs)
    (Moments.OccurrenceList.ofList ys) (ternary (rationalWidth n d.ell (j+1)))).map
    (fun (ij : (Moments.OccurrenceList.ofList xs).ID × (Moments.OccurrenceList.ofList ys).ID) =>
      ((Moments.OccurrenceList.ofList xs).value ij.1, (Moments.OccurrenceList.ofList ys).value ij.2))

/-- A vector in the cube of a nonnegative width is bounded by that width. -/
private theorem cube_abs {n : ℕ} {R : ℚ} (hR : 0 ≤ (R : ℝ)) {x : Fin n → ℚ}
    (hx : x ∈ cube R) (i : Fin n) : abs (x i : ℝ) ≤ R := by
  have h1R : -(R : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < (R : ℝ) := by
    exact_mod_cast ((mem_cube.mp hx) i)
  rw [abs_le]
  constructor <;> linarith

/-- The pairs of a merge come from the two merged lists. -/
private theorem merge_pairs_mem {n : ℕ} (xs ys : List (Vec n))
    (pairs : List ((Moments.OccurrenceList.ofList xs).ID × (Moments.OccurrenceList.ofList ys).ID)) :
    ∀ p ∈ pairs.map
        (fun (ij : (Moments.OccurrenceList.ofList xs).ID × (Moments.OccurrenceList.ofList ys).ID) =>
          ((Moments.OccurrenceList.ofList xs).value ij.1,
            (Moments.OccurrenceList.ofList ys).value ij.2)),
      p.1 ∈ xs ∧ p.2 ∈ ys := by
  intro p hp
  obtain ⟨ij, hij, hp⟩ := List.mem_map.mp hp
  subst hp
  constructor
  · simp [Moments.OccurrenceList.ofList]
  · simp [Moments.OccurrenceList.ofList]

/-- One merge scan keeps the differences that lie in the cube of the level
width; the other entries are the ones already collected. -/
private theorem mergeScanWith_entries {n : ℕ} (fee cap : ℕ) (draw : Comp (Answer Bool))
    (R r : ℚ) (D : ℕ) (M : ℝ) (hr : 0 ≤ (r : ℝ)) :
    ∀ (ps : List (Vec n × Vec n)),
      (∀ p ∈ ps, ∀ i, ((p.1 - p.2) i).den ∣ D) →
      (∀ p ∈ ps, eligible R r p.1 p.2 → ∀ i, abs ((p.1 - p.2) i : ℝ) ≤ M) →
      ∀ (left : ℕ) (xs : List (Vec n)) (ys : List (Vec n)),
        (∀ v ∈ xs, EntryOk D M v) →
        Except.ok ys ∈ (mergeScanWith fee cap draw R r ps left xs).value.support →
          ys.length ≤ max xs.length cap ∧ ∀ v ∈ ys, EntryOk D M v := by
  intro ps
  induction ps with
  | nil =>
    intro hpsden hpsmag left xs ys hxs hys
    rw [mergeScanWith] at hys
    have h1 : (Except.ok ys : Answer (List (Vec n))) = .ok xs.reverse := by
      have h2 := hys
      simp only [costed_value, PMF.mem_support_pure_iff] at h2
      exact h2
    cases h1
    refine ⟨by simp only [List.length_reverse]; omega, ?_⟩
    intro v hv
    have hv' : v ∈ xs := by
      rw [List.mem_reverse] at hv
      exact hv
    exact hxs v hv'
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    intro hpsden hpsmag left xs ys hxs hys
    have hpsden' : ∀ q ∈ ps, ∀ i, ((q.1 - q.2) i).den ∣ D := by
      intro q hq i
      exact hpsden q (List.mem_cons_of_mem _ hq) i
    have hpsmag' : ∀ q ∈ ps, eligible R r q.1 q.2 → ∀ i, abs ((q.1 - q.2) i : ℝ) ≤ M := by
      intro q hq hel i
      exact hpsmag q (List.mem_cons_of_mem _ hq) hel i
    rw [mergeScanWith] at hys
    generalize hguard : guardWork left fee = g at hys
    cases g with
    | error e =>
      have h2 := hys
      simp only [costed_value, PMF.mem_support_pure_iff] at h2
      cases h2
    | ok rest =>
      rw [Comp.value_pay] at hys
      by_cases hel : eligible R r x y
      · rw [if_pos hel] at hys
        obtain ⟨keep, _, hkeep⟩ := andThen_ok hys
        by_cases hk : keep
        · rw [if_pos hk] at hkeep
          cases hm : appendBelow cap xs (x - y) with
          | error e =>
            have h2 : Except.ok ys ∈ (Comp.pure (.error e)).value.support := by
              rw [hm] at hkeep
              exact hkeep
            simp only [Comp.value_pure, PMF.mem_support_pure_iff] at h2
            cases h2
          | ok ys' =>
            have h2 : Except.ok ys ∈ (mergeScanWith fee cap draw R r ps rest ys').value.support := by
              rw [hm] at hkeep
              exact hkeep
            obtain ⟨hys', hlt⟩ := appendBelow_ok hm
            have hxs' : ∀ v ∈ ys', EntryOk D M v := by
              intro v hv
              rw [hys'] at hv
              simp only [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact ⟨fun i => hpsden ⟨x, y⟩ (by simp) i,
                  fun i => hpsmag ⟨x, y⟩ (by simp) hel i⟩
              · exact hxs v hv
            obtain ⟨hlen, hent⟩ := ih hpsden' hpsmag' rest ys' ys hxs' h2
            have hlen' : ys'.length = xs.length + 1 := by rw [hys']; simp
            have hcap : ys'.length ≤ cap := by omega
            refine ⟨by omega, fun v hv => hent v hv⟩
        · rw [if_neg hk] at hkeep
          have hxs' : ∀ v ∈ xs, EntryOk D M v := fun v hv => hxs v hv
          obtain ⟨hlen, hent⟩ := ih hpsden' hpsmag' rest xs ys hxs' hkeep
          refine ⟨by omega, ?_⟩
          intro v hv
          exact hent v hv
      · rw [if_neg hel] at hys
        have hxs' : ∀ v ∈ xs, EntryOk D M v := fun v hv => hxs v hv
        obtain ⟨hlen, hent⟩ := ih hpsden' hpsmag' rest xs ys hxs' hys
        exact ⟨by omega, hent⟩

/-- The merge of two subtree lists returns a list at the cap, with cell
representatives of the level width. -/
private theorem merge_entries {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ)
    (xs ys : List (Vec n)) (D : ℕ) (M : ℝ)
    (hr : 0 ≤ (rationalWidth n d.ell j : ℝ))
    (hrM : (rationalWidth n d.ell j : ℝ) ≤ M)
    (hxs : ∀ v ∈ xs, EntryOk D M v) (hys : ∀ v ∈ ys, EntryOk D M v) :
    ∀ zs, Except.ok zs ∈ (merge S d j xs ys).value.support →
      zs.length ≤ Lcap n ∧ ∀ v ∈ zs, EntryOk D M v := by
  intro zs hzs
  rw [merge] at hzs
  rw [reserved] at hzs
  generalize hguard : guardWork (Wcap n S) ((3^n + xs.length + ys.length + 1) * overhead n S) = g
    at hzs
  cases g with
  | error e =>
    have h2 := hzs
    simp only [costed_value, PMF.mem_support_pure_iff] at h2
    cases h2
  | ok left =>
    rw [Comp.value_pay] at hzs
    rw [mergeScan] at hzs
    have hmem : ∀ p ∈ mergePairs d j xs ys, p.1 ∈ xs ∧ p.2 ∈ ys := by
      intro p hp
      exact merge_pairs_mem xs ys (Search.InternalWork.candidatePairIds
        (Moments.OccurrenceList.ofList xs) (Moments.OccurrenceList.ofList ys)
        (ternary (rationalWidth n d.ell (j+1)))) p hp
    have hpsden : ∀ p ∈ mergePairs d j xs ys, ∀ i, ((p.1 - p.2) i).den ∣ D := by
      intro p hp i
      obtain ⟨hpx, hpy⟩ := hmem p hp
      have hdx := (hxs p.1 hpx).1 i
      have hdy := (hys p.2 hpy).1 i
      exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hdx hdy)
    have hpsmag : ∀ p ∈ mergePairs d j xs ys,
        eligible (rationalWidth n d.ell (j+1)) (rationalWidth n d.ell j) p.1 p.2 →
          ∀ i, abs ((p.1 - p.2) i : ℝ) ≤ M := by
      intro p hp hel i
      have hel' : p.1 - p.2 ∈ cube (rationalWidth n d.ell j) ∧
          (fun k => (p.1 k + p.2 k) / 2) ∈ midpointCube (rationalWidth n d.ell (j+1)) := hel
      exact (cube_abs hr hel'.1 i).trans hrM
    obtain ⟨hlen, hent⟩ :=
      mergeScanWith_entries (overhead n S) (Lcap n) (bernoulli (q n) (attempts n S))
        (rationalWidth n d.ell (j+1)) (rationalWidth n d.ell j) D M hr
        (mergePairs d j xs ys) hpsden hpsmag left [] zs
        (by intro v hv; cases hv) hzs
    have hlen' : zs.length ≤ Lcap n := by
      have h := hlen
      rw [List.length_nil, Nat.max_eq_right (Nat.zero_le (Lcap n))] at h
      exact h
    exact ⟨hlen', hent⟩

end LinftySVP.Layered.Main
