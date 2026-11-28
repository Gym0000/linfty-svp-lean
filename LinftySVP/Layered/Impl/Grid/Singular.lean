import LinftySVP.Layered.Impl.Grid.Gram

/-! The guard uses the stored Gram scalar even for a selector without a
reduction specification. A zero determinant cannot reach the sampler. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Gram
open Algorithm Model
open scoped Matrix BigOperators
open private Candidate.IntegerPreimage.signedFactorial Candidate.IntegerPreimage.scaled_diag_product
  Candidate.IntegerPreimage.scaled_conjugate Candidate.IntegerPreimage.scaled_map from LinftySVP.Layered.Impl.Candidate

private theorem hermitian_zero {n} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hd : A.det=0) :
    A*Candidate.IntegerPreimage.scaledAdj A (n-1)=0 := by
  let xs := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  have spec : A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal xs) := by
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp,U,xs] using hA.spectral_theorem
  have det : A.det=∏ i, xs i := by simpa only [RCLike.ofReal_real_eq_id,id_eq,xs] using hA.det_eq_prod_eigenvalues
  have hz : ∏ i, xs i=0 := det ▸ hd
  rw [spec,Candidate.IntegerPreimage.scaled_conjugate,← map_mul,Candidate.IntegerPreimage.scaled_diag_product,
    hz,mul_zero,zero_smul,map_zero]

theorem signed_zero {n} (C : ZMat n) (hn : 0 < n) (det : C.det=0) : signed C hn=0 := by
  let f := Int.castRingHom ℝ
  let A := C.map f
  have tr : Cᵀ.map f=Aᴴ := by ext i j; simp [A,Matrix.conjTranspose_apply]
  have gram : (normal C).map f=Aᴴ*A := by unfold normal; rw [Matrix.map_mul (f := f),tr]
  have d : A.det=0 := by
    change (f.mapMatrix C).det=0
    rw [← f.map_det,det,map_zero]
  have gd : ((normal C).map f).det=0 := by rw [gram,Matrix.det_mul,d,mul_zero]
  have product : (normal C * adj C).map f=0 := by
    rw [Matrix.map_mul (f := f)]
    unfold adj
    rw [Candidate.IntegerPreimage.scaled_map]
    exact hermitian_zero _ (gram ▸ Matrix.isHermitian_conjTranspose_mul_self _) gd
  have cell := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ⟨0,hn⟩ ⟨0,hn⟩) product
  change ((signed C hn:ℤ):ℝ)=0 at cell
  exact_mod_cast cell

theorem original_det_of_positive {n} (d : GridData n) (hn : 0 < n)
    (h : 0 < positiveDivisor d (signed (Prime.Prepare.integers d.gamma.basis) hn)) :
    d.gamma.basis.det ≠ 0 := by
  intro eq
  have cz : (Prime.Prepare.integers d.gamma.basis).det=0 := by
    have e := congrArg Matrix.det (Prime.Prepare.integer_matrix d.gamma.basis)
    rw [← RingHom.map_det,Matrix.det_smul,eq,mul_zero] at e
    change ((Prime.Prepare.integers d.gamma.basis).det : ℚ)=0 at e
    exact_mod_cast e
  rw [signed_zero _ hn cz] at h
  simp [positiveDivisor] at h

end LinftySVP.Layered.Main.Impl.Grid.Gram
