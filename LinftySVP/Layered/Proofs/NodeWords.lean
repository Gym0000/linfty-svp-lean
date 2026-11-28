import LinftySVP.Layered.Main.Obligations
import LinftySVP.Layered.Proofs.C5.Words
import LinftySVP.Preprocessing.BasisEncoding

/-! The coordinate word bound for the reachable DFS offsets.

Every reachable node offset is a half-open cell representative of the reduced
basis of the root, so each coordinate is bounded by the columns of that basis.
The denominators divide the common mesh denominator of the run; the numerators
are the cell magnitude times that denominator.  Both fit the public payload
width, on the prime and on the composite acceptance path alike. -/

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

private theorem update_basis {n : ℕ} (g₀ : Gamma n) (A : RationalBasis n) :
    ({g₀ with basis := A} : Gamma n).basis = A := rfl

/-! ### Half-open cell representatives of the reduced basis -/

private theorem reduceCoset_cell {n : ℕ} (A : RationalBasis n) (hA : A.det ≠ 0)
    (w : Vec n) :
    ∃ f : Fin n → ℚ, (∀ j, 0 ≤ f j ∧ f j < 1) ∧ reduceCoset A w = A.mulVec f := by
  have hinv : A.mulVec ((rationalInverse A).mulVec w) = w := by
    rw [Matrix.mulVec_mulVec]
    have h : A * rationalInverse A = 1 := by
      rw [rationalInverse_eq, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]
    rw [h, Matrix.one_mulVec]
  refine ⟨(rationalInverse A).mulVec w - fun i => ((⌊(rationalInverse A).mulVec w i⌋ : ℤ) : ℚ), ?_, ?_⟩
  · intro j
    have h1 := Int.floor_le ((rationalInverse A).mulVec w j)
    have h2 := Int.lt_floor_add_one ((rationalInverse A).mulVec w j)
    simp only [Pi.sub_apply]
    constructor <;> linarith
  · have hz : reduceCoset A w
        = w - A.mulVec (fun i => ((⌊(rationalInverse A).mulVec w i⌋ : ℤ) : ℚ)) := rfl
    rw [hz, Matrix.mulVec_sub, hinv]

/-- The output of the shift is a reduced offset of the grid basis. -/
private theorem shift_output {n : ℕ} (S : ℕ) (d : GridData n) {v : Vec n}
    (h : Except.ok v ∈ (shift S d).value.support) :
    ∃ x : ℕ, v = reduceCoset d.gamma.basis (fun i => d.delta * digit (period d) x i.val) := by
  obtain ⟨x, _, hv⟩ := andThen_ok h
  simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at hv
  exact ⟨x, hv⟩

/-! ### Denominators of a reduced offset -/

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
    have hE : denLcm A ∣ md * denLcm A := Nat.dvd_mul_left (denLcm A) md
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
      (fun j => Nat.dvd_trans (hwd j) (Nat.dvd_mul_right md (denLcm A))) hE i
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
        (fun j => Nat.dvd_trans (hwd j) (Nat.dvd_mul_right md (denLcm A))) hE i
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

/-! ### The magnitude of a cell representative -/

private theorem cell_abs (a : Input) (A : RationalBasis a.n) (ell : ℚ)
    (he : ell ∈ scaleGrid a.B a.valid.1)
    (pass : (Superlattice.exactColumnRadius A : ℚ) ≤ fmax a.n ell)
    (hdet : A.det ≠ 0) (w : Vec a.n) (c : Vec a.n) (hc : c = reduceCoset A w)
    (i : Fin a.n) : |(c i : ℝ)| ≤ 2^(candidateEncodingBound a.B + 12*a.n + 18) := by
  obtain ⟨f, hf, hcf⟩ := reduceCoset_cell A hdet w
  have hmul : (c i : ℝ) = ∑ j, ((A i j : ℝ) * (f j : ℝ)) := by
    rw [hc, hcf]
    show ((↑(∑ j, A i j * f j) : ℝ)) = ∑ j, ((A i j : ℝ) * (f j : ℝ))
    push_cast
    rfl
  have h1 : |(c i : ℝ)| ≤ ∑ j, |(A i j : ℝ)| := by
    calc |(c i : ℝ)| = |∑ j, ((A i j : ℝ) * (f j : ℝ))| := by rw [hmul]
      _ ≤ ∑ j, |((A i j : ℝ) * (f j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(A i j : ℝ)| := Finset.sum_le_sum fun j _ => by
          have hf0 : (0:ℝ) ≤ (f j : ℝ) := by exact_mod_cast (hf j).1
          have hf1 : (f j : ℝ) ≤ 1 := by exact_mod_cast (hf j).2.le
          calc |(A i j : ℝ) * (f j : ℝ)| = |(A i j : ℝ)| * |(f j : ℝ)| := by rw [abs_mul]
            _ = |(A i j : ℝ)| * (f j : ℝ) := by rw [abs_of_nonneg hf0]
            _ ≤ |(A i j : ℝ)| * 1 := mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
            _ = |(A i j : ℝ)| := mul_one _
  calc |(c i : ℝ)| ≤ ∑ j, |(A i j : ℝ)| := h1
    _ ≤ ∑ j, (2:ℝ)^(candidateEncodingBound a.B + 10*(a.n+1)+8) :=
      Finset.sum_le_sum fun j _ => C5.radius_magnitude a ell he A pass i j
    _ = (a.n:ℝ) * 2^(candidateEncodingBound a.B + 10*(a.n+1)+8) := by
      simp [Finset.card_univ]
    _ ≤ 2^(candidateEncodingBound a.B + 12*a.n + 18) := by
      have hexp : a.n + (candidateEncodingBound a.B + 10*(a.n+1)+8)
          ≤ candidateEncodingBound a.B + 12*a.n + 18 := by
        have hk : 10*(a.n+1) = 10*a.n + 10 := by ring
        rw [hk]
        have h3 : 10*a.n + a.n ≤ 12*a.n := by
          have he : 10*a.n + a.n = 11*a.n := by ring
          rw [he]
          exact Nat.mul_le_mul (by omega) le_rfl
        have h4 : 10*a.n + a.n + 18 ≤ 12*a.n + 18 := Nat.add_le_add_right h3 18
        omega
      have hn : (a.n:ℝ) ≤ 2^a.n := by
        have h : a.n < 2^a.n := Nat.lt_two_pow_self
        exact_mod_cast Nat.le_of_lt h
      calc (a.n:ℝ) * 2^(candidateEncodingBound a.B + 10*(a.n+1)+8)
          ≤ 2^a.n * 2^(candidateEncodingBound a.B + 10*(a.n+1)+8) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = 2^(a.n + (candidateEncodingBound a.B + 10*(a.n+1)+8)) := by rw [← pow_add]
        _ ≤ 2^(candidateEncodingBound a.B + 12*a.n + 18) := pow_le_pow_right₀ (by norm_num) hexp

/-! ### The public width budget -/

private theorem candEnc_le_bootstrap (a : Input) :
    candidateEncodingBound a.B ≤ bootstrapBits a.n a.S := by
  have hS : size a.B = a.S := rfl
  unfold candidateEncodingBound bootstrapBits
  rw [hS]
  omega

private theorem payload_slack (a : Input) :
    12*a.n + 12 ≤ 5*a.S + 10^20*(a.n+a.S+2)^256 := by
  have hn : 1 ≤ a.n := a.valid.1
  have hXp : a.n+a.S+2 ≤ (a.n+a.S+2)^256 := by
    calc (a.n+a.S+2) = (a.n+a.S+2)^1 := by rw [pow_one]
      _ ≤ (a.n+a.S+2)^256 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 12*a.n + 12 ≤ 43*a.n := by
    have h12 : 12 ≤ 31*a.n := by
      have h31 : 31 ≤ 31*a.n := by omega
      omega
    have heq : 12*a.n + 31*a.n = 43*a.n := by ring
    omega
  calc 12*a.n+12 ≤ 43*a.n := h1
    _ ≤ 10^20*a.n := Nat.mul_le_mul (by norm_num) le_rfl
    _ ≤ 10^20*(a.n+a.S+2) := Nat.mul_le_mul le_rfl (by omega)
    _ ≤ 10^20*(a.n+a.S+2)^256 := Nat.mul_le_mul le_rfl hXp
    _ ≤ 5*a.S + 10^20*(a.n+a.S+2)^256 := by omega

private theorem budget (a : Input) :
    (candidateEncodingBound a.B + 12*a.n + 18) + 1 + a.S + meshBits a + primeBits a
      ≤ payloadBits a := by
  have hc := candEnc_le_bootstrap a
  have hs := payload_slack a
  unfold payloadBits
  omega

private theorem vec_words {n : ℕ} {v : Vec n} {z : ℤ} (h : z ∈ wordsV v) :
    ∃ i, z ∈ wordsQ (v i) := by
  simpa [wordsV, List.mem_flatten, List.mem_ofFn] using h

/-! ### The node offsets of the actual DFS -/

theorem nodeWordsBound_holds :
    ForReductions fun r => GammaSpan → ReducedWordsBound r → NodeWordsBound r := by
  intro r spec span redw
  intro a d k c h
  obtain ⟨ell, g₀, A, md, w, hscale, hgamma, hd, hsel, hvalid, hgp, hpass, hmd, hc, hden,
    hdenc⟩ := node_ctx r a h
  have hdet : A.det ≠ 0 := by
    have hsame : SameLattice A g₀.basis := by
      rw [hsel]
      exact (spec g₀.basis hvalid).1
    exact A4Math.det_ne_zero_of_sameLattice hsame hvalid.2
  have hE : denLcm A ∣ md * denLcm A := Nat.dvd_mul_left (denLcm A) md
  have hmdpos : 0 < md := by
    rw [hmd]
    exact meshDen_pos' a g₀.p ell hgp
  have hEpos : 0 < md * denLcm A := by
    have : 0 < denLcm A := denLcm_pos A
    exact Nat.mul_pos hmdpos this
  have hmd' : md.size ≤ meshBits a := by
    rw [hmd]
    obtain ⟨p, hp, hg⟩ := hgamma
    rw [← gamma_prime_tag hg] at hp
    exact meshDen_bits a g₀.p ell hscale hp hgp
  have hdl' : (denLcm A).size ≤ a.S + primeBits a + 1 := by
    obtain ⟨D, hDpos, hDsize, hDdiv⟩ := C5.reachable_denominator a ell hscale g₀ hgamma
    have hsame : SameLattice A g₀.basis := by
      rw [hsel]
      exact (spec g₀.basis hvalid).1
    have hle : denLcm g₀.basis ≤ D := Nat.le_of_dvd hDpos hDdiv
    have hsz : (denLcm g₀.basis).size ≤ D.size := Nat.size_le_size hle
    calc (denLcm A).size = (denLcm g₀.basis).size := by
            rw [Preprocessing.denLcm_eq_of_sameLattice hsame]
      _ ≤ D.size := hsz
      _ ≤ a.S + primeBits a + 1 := hDsize
  have hEsize : (md * denLcm A).size ≤ meshBits a + a.S + primeBits a + 1 := by
    exact (Encoding.natSize_mul_le md (denLcm A)).trans (by omega)
  have hbudget : (candidateEncodingBound a.B + 12*a.n + 18) + (md * denLcm A).size
      ≤ payloadBits a := by
    have h1 : (candidateEncodingBound a.B + 12*a.n + 18) + (md * denLcm A).size
        ≤ (candidateEncodingBound a.B + 12*a.n + 18) + 1 + a.S + meshBits a + primeBits a := by
      have hle := Nat.add_le_add_left hEsize (candidateEncodingBound a.B + 12*a.n + 18)
      omega
    exact h1.trans (budget a)
  have hmag (i : Fin a.n) : |(c i : ℝ)| ≤ 2^(candidateEncodingBound a.B + 12*a.n + 18) :=
    cell_abs a A ell hscale hpass hdet w c hc i
  intro z hz
  obtain ⟨i, hi⟩ := vec_words hz
  simp only [wordsQ, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl
  · show Nat.size ((c i).num.natAbs) ≤ payloadBits a
    have hdenle : (c i).den ≤ md * denLcm A := Nat.le_of_dvd hEpos (hdenc i)
    have hnum : ((c i).num.natAbs : ℝ) = |(c i : ℝ)| * (c i).den := by
      have he : ((c i).num : ℝ) = (c i : ℝ) * (c i).den := by
        exact_mod_cast (Rat.mul_den_eq_num (c i)).symm
      calc
        ((c i).num.natAbs : ℝ) = |((c i).num : ℝ)| := by
          simp only [Nat.cast_natAbs, Int.cast_abs]
        _ = |((c i : ℝ) * (c i).den)| := by rw [he]
        _ = |(c i : ℝ)| * |((c i).den : ℝ)| := by rw [abs_mul]
        _ = |(c i : ℝ)| * (c i).den := by
          rw [abs_of_nonneg (Nat.cast_nonneg (c i).den : (0:ℝ) ≤ (c i).den)]
    have hlt : ((c i).num.natAbs : ℝ) < (2:ℝ)^(candidateEncodingBound a.B + 12*a.n + 18
        + (md * denLcm A).size) := by
      calc ((c i).num.natAbs : ℝ) = |(c i : ℝ)| * (c i).den := hnum
        _ ≤ (2:ℝ)^(candidateEncodingBound a.B + 12*a.n + 18) * (Nat.cast (md * denLcm A) : ℝ) := by
            exact mul_le_mul (hmag i) (Nat.cast_le.mpr hdenle) (Nat.cast_nonneg _) (by positivity)
        _ < (2:ℝ)^(candidateEncodingBound a.B + 12*a.n + 18) * (2:ℝ)^(md * denLcm A).size := by
            exact mul_lt_mul_of_pos_left
              (by exact_mod_cast (Nat.lt_size_self (md * denLcm A))) (by positivity)
        _ = (2:ℝ)^(candidateEncodingBound a.B + 12*a.n + 18 + (md * denLcm A).size) := by
            rw [← pow_add]
    have hsz : Nat.size ((c i).num.natAbs) ≤ candidateEncodingBound a.B + 12*a.n + 18
        + (md * denLcm A).size := Nat.size_le.mpr (by exact_mod_cast hlt)
    exact hsz.trans hbudget
  · show Nat.size (c i).den ≤ payloadBits a
    have hdenle : (c i).den ≤ md * denLcm A := Nat.le_of_dvd hEpos (hdenc i)
    have hdenle' : (md * denLcm A).size ≤ payloadBits a := by
      exact (Nat.le_add_left (md * denLcm A).size
        (candidateEncodingBound a.B + 12*a.n + 18)).trans hbudget
    exact (Nat.size_le_size hdenle).trans hdenle'

end LinftySVP.Layered.Main
