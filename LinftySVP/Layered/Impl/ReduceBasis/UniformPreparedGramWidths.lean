import LinftySVP.Layered.Impl.ReduceBasis.ShortPageGramWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedGram
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCVPModel

/-! All seven maxima in the prepared Gram allowance, including indices
outside the active triangle of Gram.code. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open UniformPreparedScore (wq)
open private UniformPrepared.projectionDot UniformPrepared.widest from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedGram

theorem wq_le_twice {q : ℚ} {K : ℕ} (h : Rational.Width q K) : wq q ≤ 2*K := by
  have hn := h.num
  have hd := h.den
  change bits q.num + bits (q.den:ℤ) ≤ _
  omega

def gramWordCap (m d G : ℕ) :=
  let dotW := 1+m*(2*G+1)
  let termW := dotW+2*G
  1+2*(3*G+(G+d*(termW+1))+dotW+(dotW+G)+termW)

theorem gramWords_le {m d G : ℕ} (B : Mat m d) (h : Kern.GramWidth B G) : gramWords B ≤ gramWordCap m d G := by
  let D := 1+m*(2*G+1)
  let K := D+2*G
  have dotW (j i : Fin d) : Rational.Width (UniformPrepared.projectionDot B j i) D := by
    let f := fun k => B k j * rationalGS B i k
    have terms k := MV.width_times (h.basis k j) (h.gs i k)
    simpa only [MV.qsum_full,f,UniformPrepared.projectionDot,dotProduct,col,two_mul,D] using
      MV.width_sum f terms m le_rfl
  have ratioW (j i : Fin d) : Rational.Width (UniformPrepared.projectionDot B j i / gsSq B i) (D+G) :=
    UniformVEnumIn.width_div (dotW j i) (h.sq i)
  have termW (j i : Fin d) (r : Fin m) :
      Rational.Width (UniformPrepared.projectionDot B j i / gsSq B i * rationalGS B i r) K :=
    MV.width_mono (MV.width_times (ratioW j i) (h.gs i r)) (by unfold K; omega)
  have pref (j : Fin d) (r : Fin m) (k : ℕ) (hd : k≤d) :
      Rational.Width (Gram.projectedPrefix B (col B j) k r) (G+k*(K+1)) := by
    induction k with
    | zero => simpa only [Gram.projected_zero,Nat.zero_mul,Nat.add_zero,col] using h.basis r j
    | succ k ih =>
      let i : Fin d := ⟨k,hd⟩
      rw [Gram.projected_succ B _ i,sub_eq_add_neg]
      exact MV.width_mono (MV.width_plus (ih (by omega)) (MV.Walk.width_neg (termW j i r))) (by rw [Nat.succ_mul]; omega)
  have mx {ι : Type} [Fintype ι] (f : ι → ℚ) (L : ℕ) (wf : ∀ i, Rational.Width (f i) L) :
      UniformPrepared.widest f ≤ 2*L :=
    Finset.sup_le fun i _ => wq_le_twice (wf i)
  have a := mx (ι := Fin m × Fin d) (fun t : Fin m × Fin d => B t.1 t.2) G (fun t : Fin m × Fin d => h.basis t.1 t.2)
  have b := mx (ι := Fin d × Fin m) (fun t : Fin d × Fin m => rationalGS B t.1 t.2) G (fun t : Fin d × Fin m => h.gs t.1 t.2)
  have c := mx (ι := Fin d) (gsSq B) G h.sq
  have p := mx (ι := Fin d × Fin (d+1) × Fin m) (fun t : Fin d × Fin (d+1) × Fin m => Gram.projectedPrefix B (col B t.1) t.2.1.val t.2.2)
    (G+d*(K+1)) (fun t : Fin d × Fin (d+1) × Fin m => MV.width_mono (pref t.1 t.2.2 _ (by omega : t.2.1.val≤d))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  have e := mx (ι := Fin d × Fin d) (fun t : Fin d × Fin d => UniformPrepared.projectionDot B t.1 t.2) D (fun t : Fin d × Fin d => dotW t.1 t.2)
  have f := mx (ι := Fin d × Fin d) (fun t : Fin d × Fin d => UniformPrepared.projectionDot B t.1 t.2 / gsSq B t.2) (D+G) (fun t : Fin d × Fin d => ratioW t.1 t.2)
  have g := mx (ι := Fin d × Fin d × Fin m) (fun t : Fin d × Fin d × Fin m => UniformPrepared.projectionDot B t.1 t.2.1 / gsSq B t.2.1 * rationalGS B t.2.1 t.2.2)
    K (fun t : Fin d × Fin d × Fin m => termW t.1 t.2.1 t.2.2)
  change _ ≤ 1+2*(3*G+(G+d*(K+1))+D+(D+G)+K)
  unfold gramWords
  omega

/-- The degree in the matrix encoding is one for each of the seven stored
maxima. The caller may specialize this at any full-rank column prefix. -/
theorem gramWords_linear {m d} (B : Mat m d) (h : FullColRank B) :
    gramWords B ≤ gramWordCap m d (ShortPage.gramData B) :=
  gramWords_le B (ShortPage.gram_operands B h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
