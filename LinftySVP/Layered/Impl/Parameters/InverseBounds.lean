import LinftySVP.Layered.Impl.Leaf.InverseBounds

/-! For the public basis, the cost of Cramer's rule and Bird's division-free
determinant can be billed against the original input size. The leaf routine
also accepts larger reduced bases, which have a different input width. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.InverseBounds
open Algorithm Model Prime.Prepare ReduceBasis Leaf
open Prime.Prepare.Bird (magnitude)
open private grow_numbers from LinftySVP.Layered.Impl.Leaf.InverseBounds
open private read_matrix from LinftySVP.Layered.Impl.Leaf.InverseEntry
open private rat_words from LinftySVP.Layered.Main.Interface

def entryBits (n S : ℕ) := S+(1+n*(1+n*S))
def detBits (n S : ℕ) := n*n+n*entryBits n S+1

theorem inputWidth (a : Input) (i j : Fin a.n) : Rational.Width (a.B i j) a.S := by
  have enc := Preprocessing.matrix_entry_encoding_length_le a.B i j
  exact ⟨(rat_words _ (by simp [wordsQ] : (a.B i j).num ∈ wordsQ (a.B i j))).trans enc,
    (rat_words _ (by simp [wordsQ] : ((a.B i j).den : ℤ) ∈ wordsQ (a.B i j))).trans enc⟩

private theorem replacement (a : Input) (i j r t : Fin a.n) :
    bits (Inverse.replaced a.B i j r t) ≤ entryBits a.n a.S := by
  unfold Inverse.replaced
  by_cases e : r = j
  · subst r
    rw [Matrix.updateRow_self]
    simp only [Pi.single_apply]
    split <;> unfold entryBits <;> first | exact Nat.zero_le _ | (change 1 ≤ _; omega)
  · rw [Matrix.updateRow_ne e]
    exact Inverse.cleared_width a.B (inputWidth a) r t

theorem ready (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) :
    InversePass.WordBudget w a.B (2^entryBits a.n a.S) (detBits a.n a.S) ∧
      magnitude a.n (BirdDet.get a.n (InverseCopy.table a.B)) (2^entryBits a.n a.S) := by
  let X := a.n+a.S+payloadBits a+2
  have env : 100*X^6 ≤ (w.env 0).width :=
    fit.trans (by unfold Window.env; dsimp; omega)
  have g := grow_numbers a.n a.S X (w.env 0).width (by dsimp [X]; omega) (by dsimp [X]; omega) env
  change 2*detBits a.n a.S+1 ≤ (w.env 0).width ∧
    addressBits (SignedDet.envelope a.n (2^entryBits a.n a.S)) ≤ (w.env 0).width at g
  have den := Inverse.denominator_width a.B (inputWidth a)
  have en : entryBits a.n a.S ≤ detBits a.n a.S := by
    unfold detBits
    have := Nat.le_mul_of_pos_left (entryBits a.n a.S) a.valid.1
    omega
  have de : 1+a.n*(1+a.n*a.S) ≤ entryBits a.n a.S := Nat.le_add_left .. 
  have cleared := Inverse.cleared_width a.B (inputWidth a)
  have rep i j : magnitude a.n (BirdDet.get a.n (InverseEntry.flat (Inverse.replaced a.B i j)))
      (2^entryBits a.n a.S) := by
    intro r hr t ht
    rw [read_matrix (InverseEntry.flat_size _) ⟨r,hr⟩ ⟨t,ht⟩,InverseEntry.flat_matrix]
    exact (Nat.size_le.mp (replacement a i j ⟨r,hr⟩ ⟨t,ht⟩)).le
  refine ⟨⟨Nat.one_le_pow _ _ (by decide),(integer_widths fit).2,rep,g.2,den.trans (de.trans en),
    Inverse.determinant_width _ cleared,fun i j => Inverse.determinant_width _ (replacement a i j),g.1⟩,?_⟩
  intro i hi j hj
  rw [read_matrix (InverseCopy.table_length a.B) ⟨i,hi⟩ ⟨j,hj⟩,InverseCopy.matrix]
  exact (Nat.size_le.mp (cleared ⟨i,hi⟩ ⟨j,hj⟩)).le

end LinftySVP.Layered.Main.Impl.Parameters.InverseBounds
