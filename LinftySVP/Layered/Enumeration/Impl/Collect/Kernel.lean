import LinftySVP.Layered.Enumeration.Impl.Collect.Divide

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open scoped Classical Matrix
open private
  Candidate.IntegerPreimage.areaEnd
  Candidate.IntegerPreimage.KernelRegs
  Candidate.IntegerPreimage.KernelRegs.keep
  Candidate.IntegerPreimage.MatrixAt
  Candidate.IntegerPreimage.VectorAt
  Candidate.IntegerPreimage.magnitude
  Candidate.IntegerPreimage.adjWidth
  Candidate.IntegerPreimage.fullKernelCells
  Candidate.IntegerPreimage.makeGram
  Candidate.IntegerPreimage.makeNormalRhs
  Candidate.IntegerPreimage.buildAdj
  Candidate.IntegerPreimage.divideTest
  Candidate.IntegerPreimage.solveFee
  Candidate.IntegerPreimage.gram_and_rhs
  Candidate.IntegerPreimage.times_power
  Candidate.IntegerPreimage.gram
  Candidate.IntegerPreimage.multiply_magnitude
  Candidate.IntegerPreimage.matrix_vec_magnitude
  Candidate.IntegerPreimage.build_adj_spec
  Candidate.IntegerPreimage.adjust_low
  Candidate.IntegerPreimage.matrixAt_keep
  Candidate.IntegerPreimage.adjust_gram
  Candidate.IntegerPreimage.vectorAt_keep
  Candidate.IntegerPreimage.adjustCells
  Candidate.IntegerPreimage.normalAddr
  Candidate.IntegerPreimage.adjAddr
  Candidate.IntegerPreimage.numerator
  Candidate.IntegerPreimage.integralMatrix
  Candidate.IntegerPreimage.integralRhs
  Candidate.IntegerPreimage.scaleFactor
  Candidate.IntegerPreimage.integral_matrix_det
  Candidate.IntegerPreimage.scaled_gram
  Candidate.IntegerPreimage.mul_vec_injective
  Candidate.IntegerPreimage.cleared_preimage
  from LinftySVP.Layered.Impl.Candidate

theorem solve_readback {w : Window} {m : Memory} {n p T : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n) (det : C.det ≠ 0)
    (lo : 257 ≤ p) (cap : Candidate.IntegerPreimage.areaEnd n p ≤ w.hi) (regs : Candidate.IntegerPreimage.KernelRegs n p m)
    (read : Candidate.IntegerPreimage.MatrixAt m p C) (vec : Candidate.IntegerPreimage.VectorAt m (p+n*n) y)
    (cW : Candidate.IntegerPreimage.magnitude C T) (yW : ∀ i, (y i).natAbs ≤ 2^T)
    (cost : 2*((n+2)*Candidate.IntegerPreimage.adjWidth (2*T+n) n)+n+1 ≤ (w.env 0).width) :
    Path w (Candidate.IntegerPreimage.fullKernelCells p n) (.seq (.seq Candidate.IntegerPreimage.makeGram Candidate.IntegerPreimage.makeNormalRhs) (.seq Candidate.IntegerPreimage.buildAdj Candidate.IntegerPreimage.divideTest)) m
      (Candidate.IntegerPreimage.solveFee n) (PreimageWords C y hn p ((n+2)*Candidate.IntegerPreimage.adjWidth (2*T+n) n)) := by
  let G := 2*T+n
  let U := (n+2)*Candidate.IntegerPreimage.adjWidth G n
  have cost' : 2*U+n+1 ≤ (w.env 0).width := cost
  have tG : 2*T ≤ G := Nat.le_add_right _ _
  have gW : G ≤ U := by
    have h := Nat.le_mul_of_pos_left (Candidate.IntegerPreimage.adjWidth G n) (show 0 < n+2 by omega)
    have g : G ≤ Candidate.IntegerPreimage.adjWidth G n := by unfold Candidate.IntegerPreimage.adjWidth; omega
    exact g.trans h
  obtain ⟨z,j,normal,hj,fz,r2,gramData,rhs⟩ := Candidate.IntegerPreimage.gram_and_rhs C y hn lo cap regs read vec cW yW
    (Candidate.IntegerPreimage.times_power n (2*T)) (by (rw [max_eq_right tG]; omega))
  have transposeW : Candidate.IntegerPreimage.magnitude Cᵀ T := fun i j => cW j i
  have gramW : Candidate.IntegerPreimage.magnitude (Candidate.IntegerPreimage.gram C) G := by
    unfold G
    rw [two_mul]
    exact Candidate.IntegerPreimage.multiply_magnitude transposeW cW
  have rhsW : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G := by
    unfold G
    rw [two_mul]
    exact Candidate.IntegerPreimage.matrix_vec_magnitude transposeW yW
  obtain ⟨t,l,adj,hl,ft,Q⟩ := Candidate.IntegerPreimage.build_adj_spec (Candidate.IntegerPreimage.gram C) gramW hn lo cap cost' r2 gramData
  have r3 := Candidate.IntegerPreimage.KernelRegs.keep r2 ft (Candidate.IntegerPreimage.adjust_low lo)
  have gram' := Candidate.IntegerPreimage.matrixAt_keep gramData ft (Candidate.IntegerPreimage.adjust_gram lo)
  have rhs' := Candidate.IntegerPreimage.vectorAt_keep rhs ft (by intro j lo hi; simp [Candidate.IntegerPreimage.adjustCells,Candidate.IntegerPreimage.normalAddr,Candidate.IntegerPreimage.adjAddr,Candidate.IntegerPreimage.areaEnd] at *; omega)
  obtain ⟨q,e,divide,he,fq,out⟩ := divide_readback C y hn det lo cap r3 gram' Q rhs'
    gramW rhsW (show (n+2)*Candidate.IntegerPreimage.adjWidth G n ≤ U from le_rfl) cost'
  have sub : Candidate.IntegerPreimage.adjustCells p n ⊆ Candidate.IntegerPreimage.fullKernelCells p n := by
    intro i hi
    simp [Candidate.IntegerPreimage.adjustCells,Candidate.IntegerPreimage.fullKernelCells,Candidate.IntegerPreimage.adjAddr] at hi ⊢
    omega
  exact ⟨q,j+(l+e),normal.seq (adj.seq divide),by unfold Candidate.IntegerPreimage.solveFee; omega,
    fz.trans ((ft.mono sub).trans fq),out⟩

theorem exact_ediv_coord (a : Input) (v : Main.Vec a.n) (hv : v ∈ lattice a.B) (i : Fin a.n) :
    let C := Candidate.IntegerPreimage.integralMatrix a v
    let y := Candidate.IntegerPreimage.integralRhs a v
    let d := Candidate.IntegerPreimage.scaleFactor C a.valid.1
    Candidate.IntegerPreimage.numerator C y i / d = coord a.B v i := by
  intro C y d
  have hC : C.det ≠ 0 := Candidate.IntegerPreimage.integral_matrix_det a v
  obtain ⟨hd, hs⟩ := Candidate.IntegerPreimage.scaled_gram C hC a.valid.1
  let G := Candidate.IntegerPreimage.gram C
  have injG := Candidate.IntegerPreimage.mul_vec_injective G (by
    unfold G Candidate.IntegerPreimage.gram
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hC hC)
  have hBz : a.B.mulVec (fun j => (coord a.B v j : ℚ)) = v :=
    latticeMap_coord_pub a.valid.2 hv
  have hCz : C.mulVec (coord a.B v) = y :=
    (Candidate.IntegerPreimage.cleared_preimage a v (coord a.B v)).mpr hBz
  have hGx : G.mulVec (Candidate.IntegerPreimage.numerator C y) = G.mulVec (d • coord a.B v) := by
    calc
      G.mulVec (Candidate.IntegerPreimage.numerator C y)
          = (G * Candidate.IntegerPreimage.scaledAdj G (a.n - 1)).mulVec (C.transpose.mulVec y) := by
            unfold Candidate.IntegerPreimage.numerator
            rw [Matrix.mulVec_mulVec]
      _ = (d • (1 : Matrix (Fin a.n) (Fin a.n) ℤ)).mulVec (C.transpose.mulVec y) := by rw [hs]
      _ = d • (C.transpose.mulVec (C.mulVec (coord a.B v))) := by
            rw [hCz, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = G.mulVec (d • coord a.B v) := by
            unfold G Candidate.IntegerPreimage.gram
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [congrFun (injG hGx) i]
  exact Int.mul_ediv_cancel_left (coord a.B v i) hd

end LinftySVP.Layered.Enumeration.Impl.Collect
