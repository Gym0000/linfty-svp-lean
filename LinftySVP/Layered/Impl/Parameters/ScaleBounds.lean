import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Implementation.ClosureScaleGridMath

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Grid
open Algorithm Model ReduceBasis
open Implementation.ClosureScaleGridMath
open FasterSVP.GDD26 (encRat)
open private rat_words from LinftySVP.Layered.Main.Interface

def count (a : Input) := firstAbove a.B a.valid.1 a.valid.2
def ceilingWidth (a : Input) :=
  2*a.n+312*a.S^4+14+scaleCountBound a.n a.S*(4*a.n^3+12)

theorem encodedWidth (q : ℚ) : Rational.Width q (encRat q).length :=
  ⟨rat_words _ (by simp [wordsQ]),rat_words _ (by simp [wordsQ])⟩

theorem count_le (a : Input) : count a ≤ scaleCountBound a.n a.S := firstAbove_polynomial ..
theorem list_eq (a : Input) : scaleGrid a.B a.valid.1 = (List.range (count a)).map (scaleAt a.B) :=
  scaleGrid_eq_range ..

theorem scaleWidth (a : Input) {j : ℕ} (le : j ≤ count a) :
    Rational.Width (scaleAt a.B j) (ceilingWidth a) := by
  have e := scaleAt_encoding_with_stop a.B a.valid.1 j (le.trans (firstAbove_le ..))
  have width := encodedWidth (scaleAt a.B j)
  exact ⟨width.num.trans e,width.den.trans e⟩

theorem upperWidth (a : Input) : Rational.Width (scaleUpper a.B a.valid.1 : ℚ) a.S := by
  let g (j : Fin a.n) := rationalNorm (fun i => a.B i j)
  have hn : (Finset.univ : Finset (Fin a.n)).Nonempty := ⟨⟨0,a.valid.1⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' hn g
  let v (i : Fin a.n) : ℚ≥0 := ⟨|a.B i j|,abs_nonneg _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ hn v
  have eq : (scaleUpper a.B a.valid.1 : ℚ) = |a.B i j| :=
    congrArg NNRat.coeHom (hj.trans hi)
  rw [eq]
  have ww := encodedWidth |a.B i j|
  have le := Preprocessing.matrix_entry_encoding_length_le a.B i j
  rw [encRat_abs_length] at ww
  exact ⟨ww.num.trans le,ww.den.trans le⟩

theorem factorsWidth (a : Input) :
    bits ((a.n^3+1 : ℕ) : ℤ) ≤ ceilingWidth a ∧ bits ((a.n^3 : ℕ) : ℤ) ≤ ceilingWidth a ∧
    a.S ≤ ceilingWidth a := by
  have c : 1 ≤ scaleCountBound a.n a.S := by unfold scaleCountBound; omega
  have hc := Nat.le_mul_of_pos_left (4*a.n^3+12) c
  have size (k : ℕ) : bits (k : ℤ) ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have s := Nat.le_self_pow (by decide : 4 ≠ 0) a.S
  unfold ceilingWidth
  have := size (a.n^3+1)
  have := size (a.n^3)
  omega

theorem width_fits (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) :
    2*ceilingWidth a+3 ≤ (w.env 0).width := by
  have p : ceilingWidth a ≤ payloadBits a + (4*a.n^3+12) := by
    unfold ceilingWidth payloadBits bootstrapBits scaleCountBound
    rw [Nat.add_mul]; omega
  have base : 4*a.n^3+12 ≤ payloadBits a := by
    have term : 0 < 54*(a.n+a.S+1)^7 := by positivity
    have bound := Nat.le_mul_of_pos_left (4*a.n^3+12) term
    unfold payloadBits bootstrapBits; omega
  have x := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
  unfold stdWidth at fit
  change _ ≤ w.width+addressBits (max w.hi 0)+2
  omega

/-- The first rejected scale is included in the bound on operand widths. -/
theorem width_price (a : Input) : ceilingWidth a ≤ 1210*a.X^10 := by
  let X := a.X
  have pos : 1 ≤ X := a.positive
  have n : a.n ≤ X := by dsimp [X,Input.X]; omega
  have s : a.S ≤ X := by dsimp [X,Input.X]; omega
  have x3 : 1 ≤ X^3 := Nat.one_le_pow _ _ pos
  have x7 : 1 ≤ X^7 := Nat.one_le_pow _ _ pos
  have x10 : 1 ≤ X^10 := Nat.one_le_pow _ _ pos
  have d := Nat.pow_le_pow_left n 3
  have factor : 4*a.n^3+12 ≤ 16*X^3 := by omega
  have c : scaleCountBound a.n a.S ≤ 55*X^7 := by change 54*X^7+1 ≤ _; omega
  have prod := Nat.mul_le_mul c factor
  rw [show (55*X^7)*(16*X^3) = 880*X^10 by ring] at prod
  have s4 := (Nat.pow_le_pow_left s 4).trans (Nat.pow_le_pow_right pos (by decide : 4 ≤ 10))
  have n10 := n.trans (Nat.le_self_pow (by decide : 10 ≠ 0) X)
  change ceilingWidth a ≤ 1210*X^10
  unfold ceilingWidth
  omega

end LinftySVP.Layered.Main.Impl.Parameters.Grid
