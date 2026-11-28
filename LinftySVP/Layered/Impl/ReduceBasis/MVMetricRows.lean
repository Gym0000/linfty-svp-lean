import LinftySVP.Layered.Impl.ReduceBasis.MVPosition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def PointAt {m} (v : Memory) (p : ℕ) (x : Point m) := (p=0 ∧ x=0) ∨
  (257<p ∧ ∀ i : Fin m, Rational.Pair v (p+2*i.val) (x i))

theorem PointAt.keep {m a b p k} {x : Point m} (rep : PointAt a p x) (small : k≤257)
    (fr : SameOutside (locals k) a b) : PointAt b p x := by
  rcases rep with h|⟨high,v⟩
  · exact Or.inl h
  · exact Or.inr ⟨high,fun i => keepPair fr (outside_data small (by omega)) (outside_data small (by omega)) (v i)⟩

theorem PointAt.cell {m a p} {x : Point m} (h : PointAt a p x) (i : Fin m) :
    (p=0 ∧ x i=0) ∨ (257<p ∧ Rational.Pair a (p+2*i.val) (x i)) := by
  rcases h with ⟨pa,rfl⟩|⟨pa,q⟩
  · exact Or.inl ⟨pa,rfl⟩
  · exact Or.inr ⟨pa,q i⟩

structure MetricInput {m d} (B : Mat m d) (t : Point m) (z : Coeff d)
    (tr zr : R) (p pitch tp zp : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p pitch v
  point : PointAt v tp t
  vector : CoeffAt v zp z
  pointPtr : v tr.val=(tp : ℤ)
  vectorPtr : v zr.val=(zp : ℤ)
  literals : Literals v

theorem MetricInput.keep {m d B t z tr zr p s tp zp a b k}
    (h : @MetricInput m d B t z tr zr p s tp zp a) (low : k≤160) (th : k≤tr.val) (zh : k≤zr.val)
    (fr : SameOutside (locals k) a b) : MetricInput B t z tr zr p s tp zp b :=
  ⟨h.matrix.keep low fr,h.point.keep (by omega) fr,h.vector.keep (by omega) fr,
    (fr _ (outside_reg _ th)).trans h.pointPtr,(fr _ (outside_reg _ zh)).trans h.vectorPtr,local_literals fr h.literals⟩

theorem metric_inputs {m d} {B : Mat m d} {t : Point m} {z : Coeff d} {tr zr : R} {p s tp zp v}
    (input : MetricInput B t z tr zr p s tp zp v) (th : 100≤tr.val) (zh : 100≤zr.val)
    (i : Fin m) (ix : v 100=(i.val : ℤ)) :
    ∃ a b, Physical (positionRow 100 zr) v a ∧ Physical (getQ 102 tr 100) a b ∧
      SameOutside (locals 100) v a ∧ SameOutside (pairWrites 102) a b ∧
      Rational.Pair b 90 (position B z i) ∧ Rational.Pair b 102 (t i) := by
  obtain ⟨a,first,fr,q⟩ := positionRow_path B z i p s zp 100 zr (by decide) zh v
    input.matrix input.vector input.vectorPtr ix input.literals
  have h := input.keep (by decide : 100≤160) th zh fr
  obtain ⟨b,read,f,x⟩ := getQ_path 102 tr 100 a tp i.val (t i) (by decide) (by decide)
    (by omega) h.pointPtr ((fr 100 (by decide)).trans ix) h.literals.2.1 (h.point.cell i)
  exact ⟨a,b,first,read,fr,f,keepPair f (by decide) (by decide) q,x⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
