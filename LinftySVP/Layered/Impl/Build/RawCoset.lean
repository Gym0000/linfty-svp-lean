import LinftySVP.Layered.Impl.Build.ClearSystem

/-! The CPU also terminates on available packets produced by an unspecified
reduction. Even a singular basis has a definite numerical output. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open scoped Matrix BigOperators Classical
open private RightCoset.node_rep RightCoset.shift_rep RightCoset.inverse_frac from LinftySVP.Layered.Impl.Build.RightCoset
open private cast_mulVec from LinftySVP.Layered.Impl.Build.Quotient
open private Candidate.IntegerPreimage.scaled_conjugate Candidate.IntegerPreimage.scaled_diag_product
  Candidate.IntegerPreimage.scaled_map Candidate.IntegerPreimage.gram Candidate.IntegerPreimage.scaleFactor
  from LinftySVP.Layered.Impl.Candidate

private theorem floor_sign {r a d k c} (node : NodeAt r a d k c) {v} (hv : Except.ok v ∈ (shift a.S d).value.support)
    (regular : d.gamma.basis.det ≠ 0) (i : Fin a.n) :
    ⌊(rationalInverse d.gamma.basis).mulVec (v-c) i⌋ =
      if (rationalInverse d.gamma.basis).mulVec (v-c) i < 0 then -1 else 0 := by
  obtain ⟨u,hu⟩ := RightCoset.node_rep node
  obtain ⟨s,hs⟩ := RightCoset.shift_rep d hv
  rw [Matrix.mulVec_sub,Pi.sub_apply,hu,hs,RightCoset.inverse_frac regular,RightCoset.inverse_frac regular]
  have pos := Int.fract_nonneg ((rationalInverse d.gamma.basis).mulVec s i)
  have hi := Int.fract_lt_one ((rationalInverse d.gamma.basis).mulVec s i)
  have pos' := Int.fract_nonneg ((rationalInverse d.gamma.basis).mulVec u i)
  have hi' := Int.fract_lt_one ((rationalInverse d.gamma.basis).mulVec u i)
  split <;> apply Int.floor_eq_iff.mpr <;> constructor <;> push_cast <;> linarith

private theorem zero_factor {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hn : 0<n) (singular : C.det = 0) :
    denominator C hn = 0 := by
  let G := Candidate.IntegerPreimage.gram C
  let f := Int.castRingHom ℝ
  let M := C.map f
  have tr : Cᵀ.map f = Mᴴ := by ext i j; simp [M,Matrix.conjTranspose_apply]
  have normal : G.map f = Mᴴ*M := by rw [show G=Cᵀ*C from rfl,Matrix.map_mul (f := f),tr]
  have h : (G.map f).IsHermitian := normal ▸ Matrix.isHermitian_conjTranspose_mul_self _
  have zero : M.det = 0 := by
    change (f.mapMatrix C).det = _
    rw [← f.map_det,singular,map_zero]
  let vals := h.eigenvalues
  let U := h.eigenvectorUnitary
  have diag : G.map f = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal vals) := by
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp,U,vals] using h.spectral_theorem
  have all : ∏ i, vals i = 0 := by
    have e : (G.map f).det = ∏ i, vals i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq,vals] using h.det_eq_prod_eigenvalues
    exact e.symm.trans (by rw [normal,Matrix.det_mul,zero,mul_zero])
  have prod : (G * Candidate.IntegerPreimage.scaledAdj G (n-1)).map f = 0 := by
    rw [Matrix.map_mul (f := f),Candidate.IntegerPreimage.scaled_map,diag,
      Candidate.IntegerPreimage.scaled_conjugate,← map_mul,Candidate.IntegerPreimage.scaled_diag_product,
      all,mul_zero,zero_smul,map_zero]
  have z : (denominator C hn : ℝ) = 0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A ⟨0,hn⟩ ⟨0,hn⟩) prod
  exact_mod_cast z

private theorem integer_singular {n} (A : RationalBasis n) (v c : Vec n) (h : A.det = 0) :
    (intMatrix (commonDen A v c) A).det = 0 := by
  let D := commonDen A v c
  let C := intMatrix D A
  have mat : C.map (Int.castRingHom ℚ) = (D:ℚ) • A := by ext i j; exact (representations A v c).1 i j
  have e := (Int.castRingHom ℚ).map_det C
  change (C.det:ℚ) = (C.map (Int.castRingHom ℚ)).det at e
  rw [mat,Matrix.det_smul,h,mul_zero] at e
  exact_mod_cast e

/-- The shared-offset correction is valid for every raw selector. The
singular branch has zero factor and the rational inverse is the zero matrix. -/
theorem right_rat_raw {r a d k c} (node : NodeAt r a d k c) {v}
    (hv : Except.ok v ∈ (shift a.S d).value.support) (i : Fin a.n) :
    let D := commonDen d.gamma.basis v c
    let C := intMatrix D d.gamma.basis
    let y := intRhs D v c
    let b := fun j => (bit (numerators C y j) (denominator C a.valid.1) : ℤ)
    Rat.normalize (rowValue C y b i) D (common_pos _ _ _).ne' = reduceCoset d.gamma.basis (v-c) i := by
  let A := d.gamma.basis
  let D := commonDen A v c
  let C := intMatrix D A
  let y := intRhs D v c
  let b (j : Fin a.n) : ℤ := bit (numerators C y j) (denominator C a.valid.1)
  obtain ⟨mat,vec⟩ := representations A v c
  have mEq : C.map (Int.castRingHom ℚ) = (D:ℚ) • A := by ext l j; exact mat l j
  have masks (j : Fin a.n) : (b j : ℚ) = -((⌊(rationalInverse A).mulVec (v-c) j⌋ : ℤ) : ℚ) := by
    by_cases singular : A.det = 0
    · have fac := zero_factor C a.valid.1 (integer_singular A v c singular)
      dsimp only [b]; simp [bit,fac,rationalInverse,singular]
    · have idx := mask_correct A (v-c) C y D (common_pos A v c) a.valid.1 (regular_int A v c singular) singular mat vec j
      have fl := floor_sign node hv singular j
      change ⌊(rationalInverse A).mulVec (v-c) j⌋ = (if (rationalInverse A).mulVec (v-c) j < 0 then -1 else 0) at fl
      rw [fl]
      by_cases sign : numerators C y j * denominator C a.valid.1 < 0
      · simp [b,bit,sign,idx.mp sign]
      · simp [b,bit,sign,idx.not.mp sign]
  have value : (fun j => (b j : ℚ)) = -(fun j => ((⌊(rationalInverse A).mulVec (v-c) j⌋ : ℤ):ℚ)) := funext masks
  change Rat.normalize (rowValue C y b i) D _ = reduceCoset A (v-c) i
  rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_div,rowValue,Int.cast_add,vec,cast_mulVec,mEq,
    Matrix.smul_mulVec,value,Matrix.mulVec_neg,reduceCoset]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.sub_apply]
  have nz : (D:ℚ) ≠ 0 := by exact_mod_cast (common_pos A v c).ne'
  field_simp; ring

end LinftySVP.Layered.Main.Impl.Build.RightCore
