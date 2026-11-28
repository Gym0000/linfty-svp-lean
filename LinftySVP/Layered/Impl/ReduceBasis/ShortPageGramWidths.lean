import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

/-! Gram operands with dimensions kept separate from encoded input width.
This avoids squaring the encoding bound of the returned slide basis. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open SlideGramSize
open private C5.ArithmeticProof.block_projection C5.ArithmeticProof.leading
  C5.ArithmeticProof.intervalCols from LinftySVP.Layered.Proofs.C5.Arithmetic
open private SlideGramSize.ofLength SlideGramSize.lengthOfWidth
  from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
open private C5.Widths.pool_power from LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

def gramResidual {m d} (B : Mat m d) :=
  2+3*width B+inverseWidth d (2*width B+m)+2*d+m

def gramData {m d} (B : Mat m d) :=
  (6*(width B+gramResidual B+m)+3)+(4*SlideVolume.volumeWidth B+3)+(6*gramResidual B+3)

theorem residual_common {m d} (B : Mat m d) (full : FullColRank B)
    (j : Fin d) (k : ℕ) (hk : k ≤ j.val) :
    Common (fun r (_ : Fin 1) => Gram.projectedPrefix B (col B j) k r) (gramResidual B) := by
  let s := width B
  have kd : k ≤ d := by omega
  let F := C5.ArithmeticProof.leading B k (by omega)
  let J := C5.ArithmeticProof.intervalCols B k (d-k) (by omega)
  have f : Common F s := (Common.input B).select id (Fin.castLE (by omega))
  have suffix : Common J s := (Common.input B).select id (fun t => ⟨k+t.val,by omega⟩)
  have mat := ((Common.one m).sub ((f.mul ((f.transpose.mul f).inv)).mul f.transpose)).mul suffix
  have iw : inverseWidth k (s+s+m) ≤ inverseWidth d (2*s+m) := by
    unfold inverseWidth
    have kk := Nat.mul_le_mul kd kd
    have kw := Nat.mul_le_mul_right (2*s+m) kd
    simp only [two_mul] at kw ⊢
    omega
  have total : Common (C5.block B k (d-k)) (gramResidual B) := by
    rw [C5.ArithmeticProof.block_projection B full k (d-k) (by omega)]
    apply mat.mono
    change 1+(s+inverseWidth k (s+s+m)+k+s+k)+1+s+m ≤ _
    dsimp only [gramResidual]
    change _ ≤ 2+3*s+inverseWidth d (2*s+m)+2*d+m
    omega
  let x : Fin (d-k) := ⟨j.val-k,by omega⟩
  have colId : k+x.val=j.val := by dsimp [x]; omega
  have good : k+x.val < d := colId ▸ j.isLt
  have eq := Gram.projected_block B k (d-k) x good
  have same : (⟨k+x.val,good⟩ : Fin d)=j := Fin.ext colId
  rw [same] at eq
  exact (show (fun r (_ : Fin 1) => Gram.projectedPrefix B (col B j) k r) =
      (C5.block B k (d-k)).submatrix id (fun _ : Fin 1 => x) by
        funext r _; exact (congrFun eq r).symm) ▸ total.select id (fun _ : Fin 1 => x)

theorem gram_operands {m d} (B : Mat m d) (full : FullColRank B) :
    Kern.GramWidth B (gramData B) := by
  let s := width B
  let t := gramResidual B
  let v := SlideVolume.volumeWidth B
  let W := gramData B
  have start := Common.input B
  have S (j : Fin d) : Common (fun r (_ : Fin 1) => rationalGS B j r) t := by
    have c := residual_common B full j j.val le_rfl
    rw [Gram.projected_column] at c
    exact c
  have gs (j : Fin d) (r : Fin m) : (encRat (rationalGS B j r)).length ≤ 6*t+3 := (S j).entry r 0
  have sq (j : Fin d) : (encRat (gsSq B j)).length ≤ 4*v+3 :=
    SlideGramSize.lengthOfWidth _ (SlideVolume.operands B full j).2.1
  have dot (j i : Fin d) : (encRat (col B j ⬝ᵥ rationalGS B i)).length ≤ 6*(s+t+m)+3 := by
    have x : Common (B.submatrix id fun _ : Fin 1 => j) s := start.select id (fun _ : Fin 1 => j)
    exact (x.transpose.mul (S i)).entry 0 0
  have ratio (j i : Fin d) :
      (encRat ((col B j ⬝ᵥ rationalGS B i)/gsSq B i)).length ≤ (6*(s+t+m)+3)+(4*v+3) := by
    rw [div_eq_mul_inv]
    have len := Encoding.encRat_mul_length_le (col B j ⬝ᵥ rationalGS B i) (gsSq B i)⁻¹
    rw [encRat_inv_length] at len
    exact len.trans (Nat.add_le_add (dot j i) (sq i))
  have pool : (6*(s+t+m)+3)+(4*v+3)+(6*t+3)=W := rfl
  constructor
  · intro r j; apply SlideGramSize.ofLength; exact (start.entry r j).trans (by omega)
  · intro j r; exact SlideGramSize.ofLength _ ((gs j r).trans (by omega))
  · intro j; exact SlideGramSize.ofLength _ ((sq j).trans (by omega))
  · intro j k hk r
    exact SlideGramSize.ofLength _ (((residual_common B full j k hk).entry r 0).trans (by omega))
  · intro j i _; exact SlideGramSize.ofLength _ ((dot j i).trans (by omega))
  · intro j i _; exact SlideGramSize.ofLength _ ((ratio j i).trans (by omega))
  · intro j i _ r
    apply SlideGramSize.ofLength
    exact (Encoding.encRat_mul_length_le _ _).trans
      ((Nat.add_le_add (ratio j i) (gs i r)).trans pool.le)

theorem gram_data_power {m d x e} (hx : 2 ≤ x) (B : Mat m d)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    gramData B ≤ x^(e+40) := by
  unfold gramData gramResidual inverseWidth SlideVolume.volumeWidth
  c5_matrix_bound hx

theorem gram_widths_std {m d} {a : Input} (B : Mat m d)
    (hm : m ≤ a.n) (hd : d ≤ a.n) {e : ℕ} (small : e+56 ≤ 1536)
    (wb : width B ≤ (C5.Widths.scale a)^e) : Kern.Widths m (gramData B) (stdWidth a) := by
  have hx := C5.Widths.two a
  have mX := hm.trans (C5.Widths.dimension a)
  have pool : 1+m*(2*gramData B+1)+(3*gramData B+2)+(2*gramData B+1)+gramData B ≤
      (C5.Widths.scale a)^(e+56) := by
    simpa only [Nat.add_assoc] using C5.Widths.pool_power hx mX (gram_data_power hx B mX (hd.trans (C5.Widths.dimension a)) wb)
  have upper := C5.Widths.std pool small
  exact ⟨by unfold gramData; omega,by omega,by omega,by omega,by omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
