import LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGramSize
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.block_projection C5.ArithmeticProof.leading C5.ArithmeticProof.intervalCols
  from LinftySVP.Layered.Proofs.C5.Arithmetic

def residualWidth {m d} (B : Mat m d) := 64*(C5.width B+2)^2
def gramWidth {m d} (B : Mat m d) := 1024*(C5.width B+2)^2

theorem residualCommon {m d} (B : Mat m d) (full : FullColRank B) (j : Fin d) (k : ℕ) (hk : k≤j.val) :
    Common (fun r (_ : Fin 1) => Gram.projectedPrefix B (col B j) k r) (residualWidth B) := by
  let s := C5.width B
  have rows : m≤ s := by dsimp [s,C5.width]; omega
  have dim : d≤ s := by dsimp [s,C5.width]; omega
  have ks : k≤ s := by omega
  have inside : k+(d-k)≤d := by omega
  let F := C5.ArithmeticProof.leading B k (by omega)
  let J := C5.ArithmeticProof.intervalCols B k (d-k) inside
  have f : Common F s := (Common.input B).select id (Fin.castLE (by omega))
  have suffix : Common J s := (Common.input B).select id (fun t => ⟨k+t.val,by omega⟩)
  let g := s+s+m
  let iw := inverseWidth k g
  have inv : Common (F.transpose*F)⁻¹ iw := (f.transpose.mul f).inv
  have mat := ((Common.one m).sub ((f.mul inv).mul f.transpose)).mul suffix
  have total : Common (C5.block B k (d-k)) (residualWidth B) := by
    rw [C5.ArithmeticProof.block_projection B full k (d-k) inside]
    apply mat.mono
    have gm : g≤3*s := by dsimp [g]; omega
    have a := Nat.mul_le_mul ks ks
    have b := Nat.mul_le_mul ks gm
    dsimp only [iw,inverseWidth,residualWidth,s] at *
    nlinarith
  let x : Fin (d-k) := ⟨j.val-k,by omega⟩
  have colId : k+x.val=j.val := by dsimp [x]; omega
  have good : k+x.val<d := colId ▸ j.isLt
  have eq := Gram.projected_block B k (d-k) x good
  have same : (⟨k+x.val,good⟩ : Fin d)=j := Fin.ext colId
  rw [same] at eq
  exact (show (fun r (_ : Fin 1) => Gram.projectedPrefix B (col B j) k r) =
      (C5.block B k (d-k)).submatrix id (fun _ : Fin 1 => x) by
        funext r _; exact (congrFun eq r).symm) ▸ total.select id (fun _ : Fin 1 => x)

private theorem ofLength (q : ℚ) {n} (le : (encRat q).length≤n) : Rational.Width q n := by
  rw [Encoding.encRat_length] at le
  exact ⟨by change q.num.natAbs.size≤n; omega,by change q.den.size≤n; omega⟩

private theorem lengthOfWidth (q : ℚ) {n} (h : Rational.Width q n) : (encRat q).length≤4*n+3 := by
  obtain ⟨num,den⟩ := h
  change q.num.natAbs.size≤n at num; change q.den.size≤n at den
  rw [Encoding.encRat_length]; omega

/-- All seven operand families read and written by the vendor-independent
Gram program, including every partial residual and each correction product. -/
theorem gramOperands {m d} (B : Mat m d) (full : FullColRank B) : Kern.GramWidth B (gramWidth B) := by
  let s := C5.width B
  let t := residualWidth B
  let W := gramWidth B
  have rows : m≤ s := by dsimp [s,C5.width]; omega
  have ds : d≤ s := by dsimp [s,C5.width]; omega
  have sqCost : SlideVolume.volumeWidth B ≤ 6*s*s+2*s+2 := by
    have h := Nat.mul_le_mul_left (6*s) ds
    dsimp only [SlideVolume.volumeWidth,s] at *; omega
  have pool : (6*(s+t+m)+3)+(4*(6*s*s+2*s+2)+3)+(6*t+3)≤W := by
    dsimp only [t,W,gramWidth,residualWidth,s] at *; nlinarith
  have start := Common.input B
  have S (j : Fin d) : Common (fun r (_ : Fin 1) => rationalGS B j r) t := by
    have c := residualCommon B full j j.val le_rfl
    rw [Gram.projected_column] at c; exact c
  have gs (j : Fin d) (r : Fin m) : (encRat (rationalGS B j r)).length≤6*t+3 := (S j).entry r 0
  have sq (j : Fin d) : (encRat (gsSq B j)).length≤4*(6*s*s+2*s+2)+3 := by
    exact (lengthOfWidth _ (SlideVolume.operands B full j).2.1).trans (by omega)
  have dot (j i : Fin d) : (encRat (col B j ⬝ᵥ rationalGS B i)).length≤6*(s+t+m)+3 := by
    let X : Mat m 1 := B.submatrix id fun _ => j
    have x : Common X s := start.select id (fun _ : Fin 1 => j)
    exact (x.transpose.mul (S i)).entry 0 0
  have ratio (j i : Fin d) : (encRat ((col B j ⬝ᵥ rationalGS B i)/gsSq B i)).length≤
      (6*(s+t+m)+3)+(4*(6*s*s+2*s+2)+3) := by
    rw [div_eq_mul_inv]
    have len := Encoding.encRat_mul_length_le (col B j ⬝ᵥ rationalGS B i) (gsSq B i)⁻¹
    rw [encRat_inv_length] at len
    exact len.trans (Nat.add_le_add (dot j i) (sq i))
  constructor
  · intro r j; apply ofLength; exact (start.entry r j).trans (by omega)
  · intro j r; exact ofLength _ ((gs j r).trans (by omega))
  · intro j; exact ofLength _ ((sq j).trans (by omega))
  · intro j k hk r; exact ofLength _ (((residualCommon B full j k hk).entry r 0).trans (by omega))
  · intro j i _; exact ofLength _ ((dot j i).trans (by omega))
  · intro j i _; exact ofLength _ ((ratio j i).trans (by omega))
  · intro j i _ r
    apply ofLength
    exact (Encoding.encRat_mul_length_le _ _).trans ((Nat.add_le_add (ratio j i) (gs i r)).trans pool)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGramSize
