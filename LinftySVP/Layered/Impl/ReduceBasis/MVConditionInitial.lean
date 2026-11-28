import LinftySVP.Layered.Impl.ReduceBasis.MVBasicPreparation
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionPort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Condition
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open ArrayAudit (Words facts)

theorem seed_gap {m d} (B : Mat m d) {p i : ℕ} (hp : 257<p) (hi : i≤257)
    (gap : i < 160 ∨ 169 ≤ i) : facts (Rank.seed p B) i=none := by
  let a := putAt (∅ : Words) 160 [m,d,2*d]
  change (putAt (putAt a 164 [p,0,0,0,p+2*m*d]) p (basisData B))[i]?=none
  rw [Plane.put_before _ _ _ (by omega)]
  rcases gap with small|large
  · rw [Plane.put_before _ _ _ (by omega)]
    exact Plane.put_before _ _ _ small
  · rw [Plane.put_after _ _ _ (by simp; omega)]
    exact Plane.put_after _ _ _ (by simp; omega)

theorem raw_of_count {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) (k : ℕ) {u : Memory}
    (src : Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount k)) u) :
    Represents (facts (Rank.seed p B)) u ∧ u 251=(k : ℤ) := by
  rw [ArrayAudit.facts_insert] at src
  refine ⟨?_,src 251 _ (by simp [Put,ConditionPort.prefixCount])⟩
  intro i z hz
  by_cases eq : i=251
  · subst i
    rw [seed_gap (i := 251) B hp (by decide) (Or.inr (by decide))] at hz
    contradiction
  · exact src i z (by simpa [Put,ConditionPort.prefixCount,eq] using hz)

theorem emptyPrefix {m d} (B : Mat m d) (k : ℕ) (empty : k=0 ∨ d=0) :
    conditionPrefix B k=lll B := by
  have nil : (List.range d).reverse.take k=[] := by rcases empty with h|h <;> simp [h]
  simp only [conditionPrefix,nil,List.foldlM_nil,Pure.pure,Bind.bind,paid,List.append_nil,Nat.add_zero,Nat.max_zero]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Condition
