import LinftySVP.Layered.Enumeration.Impl.Collect.Common

/-! Denominator clearing on the coordinate-only packet. The matrix and
vector are read from the two input arrays at their shifted ABI offsets. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical Matrix
open Implementation.MatrixParsing (matrixValues matrixValues_length)

def coordinatePayload (a : Input) (v : Vec a.n) := wordsB a.B ++ wordsV v

structure CoordinateRegs (a : Input) (w : Window) (m : Memory) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  two : m 6 = 2
  dim : m 7 = a.n
  proposed : m 39 = (w.ptr+2+2*(a.n*a.n) : ℕ)

open private
  Candidate.Ratio Candidate.Ratio.ofRat Candidate.Ratio.small
  Candidate.Coordinates Candidate.Coordinates.keep
  Candidate.basis_fraction Candidate.fractionWords Candidate.vector_coordinates
  Candidate.word_vec_rat Candidate.ReadWords
  Candidate.IntegerPreimage.entryEnd Candidate.IntegerPreimage.denWidth
  Candidate.IntegerPreimage.normalizationCells Candidate.IntegerPreimage.clearFractions
  Candidate.IntegerPreimage.cleared Candidate.IntegerPreimage.commonDen
  Candidate.IntegerPreimage.workspace_capacity Candidate.IntegerPreimage.fraction_coordinates
  Candidate.IntegerPreimage.common_den_bound Candidate.IntegerPreimage.den_positive
  Candidate.IntegerPreimage.denominator_product Candidate.IntegerPreimage.matrixValue_bits
  Candidate.IntegerPreimage.denCells Candidate.IntegerPreimage.matrixDen
  Candidate.IntegerPreimage.scaled_array Candidate.IntegerPreimage.scaleCells
  Candidate.IntegerPreimage.scaleScratch
  from LinftySVP.Layered.Impl.Candidate

/-- The two source pointers are the physical matrix and vector in the packet.
The remaining offsets and the arithmetic kernels are shared with C2. -/
theorem normalize_coordinates {a : Input} {W w : Window} {v : Vec a.n} {m : Memory}
    (data : PacketData w (coordinatePayload a v) m) (regs : CoordinateRegs a w m)
    (high : w.hi ≤ W.hi)
    (size : sized w a 2 (coordinatePayload a v))
    (rawPtr : m 51 = (w.ptr+2 : ℕ)) (square : m 50 = (a.n*a.n : ℕ))
    (matrix : m 43 = Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v))
    (vector : m 44 = (Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v)+a.n*a.n : ℕ))
    (den : m 49 = 1)
    (vw : WordBound a (wordsV v)) (width : payloadBits a+Candidate.IntegerPreimage.denWidth a+1 ≤ (W.env 0).width) :
    let p := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v)
    Path W (Candidate.IntegerPreimage.normalizationCells p a.n) Candidate.IntegerPreimage.clearFractions m (19*(a.n*a.n+a.n)+22)
      (fun u => Candidate.ReadWords u p ((matrixValues a.B).map (Candidate.IntegerPreimage.cleared (Candidate.IntegerPreimage.commonDen a v))) ∧
        Candidate.ReadWords u (p+a.n*a.n) ((List.ofFn v).map (Candidate.IntegerPreimage.cleared (Candidate.IntegerPreimage.commonDen a v)))) := by
  let p := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v)
  let mat := matrixValues a.B; let vec := List.ofFn v
  let raw := w.ptr+2; let cand := w.ptr+2+2*(a.n*a.n)
  have above := w.above
  have endAt : p = cand+2*a.n := by
    simp only [p,cand,Candidate.IntegerPreimage.entryEnd,coordinatePayload,List.length_append,basisLength,vectorLength]; omega
  have mlen : mat.length = a.n*a.n := matrixValues_length _
  have vlen : vec.length = a.n := List.length_ofFn
  have aroom : p+4*(a.n*a.n)+2*a.n ≤ w.hi := Candidate.IntegerPreimage.workspace_capacity a size
  have rawEnd : raw+2*mat.length ≤ p := by rw [mlen,endAt]; unfold raw cand; omega
  have atV : 257 ≤ cand := by unfold cand; omega
  have vStored := stored_right (xs := wordsB a.B) data.word
  rw [basisLength, show w.ptr+1+(1+2*(a.n*a.n)) = cand by unfold cand; omega] at vStored
  have vecRead : Candidate.Coordinates m cand 2 vec := Candidate.vector_coordinates v vStored
  have rawStored : Stored m (w.ptr+1) ([(a.n : ℤ)] ++ Candidate.fractionWords mat) :=
    (show wordsB a.B = [(a.n : ℤ)] ++ Candidate.fractionWords mat by simp [Candidate.basis_fraction,mat]) ▸ stored_left data.word
  have rawRead : Candidate.Coordinates m raw 2 mat := by
    simpa [raw,Nat.add_assoc] using Candidate.IntegerPreimage.fraction_coordinates (stored_right (xs := [(a.n : ℤ)]) rawStored)
  have vw' (q : ℚ) (h : q ∈ vec) : Candidate.Ratio.small (payloadBits a) (Candidate.Ratio.ofRat q) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact Candidate.word_vec_rat v vw i
  have denCap := Candidate.IntegerPreimage.common_den_bound a v vw
  have ca : 1*(mat.map Rat.den).prod ≤ 2^Candidate.IntegerPreimage.denWidth a := by
    rw [Nat.one_mul]; exact (Nat.le_mul_of_pos_right _ (Candidate.IntegerPreimage.den_positive vec)).trans denCap
  have wd : max (payloadBits a) (Candidate.IntegerPreimage.denWidth a)+1 ≤ (W.env 0).width :=
    (Nat.add_le_add_right (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) 1).trans width
  obtain ⟨u,k,denB,hk,fu,pd⟩ := Candidate.IntegerPreimage.denominator_product mat 51 50 rawPtr (mlen.symm ▸ square)
    (by decide) regs.one regs.zero regs.two den rawRead (by omega)
    (by omega) (by rw [mlen]; omega) (fun q h => (Candidate.IntegerPreimage.matrixValue_bits a q h).2) ca wd
  have keep (q : ℕ) (h : q ≤ 48) : u q = m q := fu q (by simp [Candidate.IntegerPreimage.denCells]; omega)
  obtain ⟨t,l,denV,hl,ft,fullDen⟩ := Candidate.IntegerPreimage.denominator_product vec 39 7
    ((keep 39 (by decide)).trans regs.proposed) ((keep 7 (by decide)).trans (vlen.symm ▸ regs.dim))
    (by decide) ((keep 4 (by decide)).trans regs.one) ((keep 5 (by decide)).trans regs.zero)
    ((keep 6 (by decide)).trans regs.two) (by simpa [Candidate.IntegerPreimage.matrixDen,mat] using pd)
    (Candidate.Coordinates.keep vecRead fu (by intro i h; simp [Candidate.IntegerPreimage.denCells]; omega))
    atV (by omega) (by rw [vlen]; omega) (fun q h => (vw' q h).2) denCap wd
  have frame := fu.trans ft
  obtain ⟨x,e,scaleB,he,fx,matOut⟩ := Candidate.IntegerPreimage.scaled_array mat 51 43 50 (by decide) (by decide) (by decide)
    ((frame 51 (by decide)).trans rawPtr) ((frame 43 (by decide)).trans matrix)
    ((frame 50 (by decide)).trans (mlen.symm ▸ square))
    ((frame 4 (by decide)).trans regs.one) ((frame 6 (by decide)).trans regs.two)
    ((frame 5 (by decide)).trans regs.zero) fullDen
    (Candidate.Coordinates.keep rawRead frame (by intro i h; simp [Candidate.IntegerPreimage.denCells]; omega))
    (by omega) rawEnd (by rw [mlen]; omega) (Candidate.IntegerPreimage.matrixValue_bits a) denCap width
  have stable (r : ℕ) (lo : r ≤ 49) : x r = t r := fx r (by simp [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch]; omega)
  have rv := Candidate.Coordinates.keep
    (Candidate.Coordinates.keep vecRead frame (by intro i h; simp [Candidate.IntegerPreimage.denCells]; omega)) fx (by
      intro i h; simp [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch]
      have : cand+i*2+1 < p := by rw [endAt]; rw [vlen] at h; omega
      omega)
  obtain ⟨z,j,scaleV,hj,fz,vecOut⟩ := Candidate.IntegerPreimage.scaled_array vec 39 44 7 (by decide) (by decide) (by decide)
    (((stable 39 (by decide)).trans (frame 39 (by decide))).trans regs.proposed)
    (((stable 44 (by decide)).trans (frame 44 (by decide))).trans vector)
    (((stable 7 (by decide)).trans (frame 7 (by decide))).trans (vlen.symm ▸ regs.dim))
    (((stable 4 (by decide)).trans (frame 4 (by decide))).trans regs.one)
    (((stable 6 (by decide)).trans (frame 6 (by decide))).trans regs.two)
    (((stable 5 (by decide)).trans (frame 5 (by decide))).trans regs.zero)
    ((stable 49 (by decide)).trans fullDen) rv atV (by omega) (by rw [vlen]; omega) vw' denCap width
  have include₁ : Candidate.IntegerPreimage.scaleCells p mat.length ⊆ Candidate.IntegerPreimage.normalizationCells p a.n := fun i h => by
    simp only [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.normalizationCells,Finset.mem_union,Finset.mem_Ico,mlen] at h ⊢
    exact Or.inr (h.imp_right fun k => by omega)
  have include₂ : Candidate.IntegerPreimage.scaleCells (p+a.n*a.n) vec.length ⊆ Candidate.IntegerPreimage.normalizationCells p a.n := fun i h => by
    simp only [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.normalizationCells,Finset.mem_union,Finset.mem_Ico,vlen] at h ⊢
    exact Or.inr (h.imp_right fun k => by omega)
  rw [mlen] at hk he; rw [vlen] at hl hj
  exact ⟨z,k+(l+(e+j)),denB.seq (denV.seq (scaleB.seq scaleV)),by omega,
    (frame.mono Finset.subset_union_left).trans ((fx.mono include₁).trans (fz.mono include₂)),
    fun i hi => by
      have h := hi; simp only [List.length_map,matrixValues_length] at h
      rw [fz _ (by simp [Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch]; omega)]
      exact matOut i hi,
    vecOut⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
