import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def Packed {d} (m : Memory) (p : ℕ) (V : List (Coeff d)) := ∀ i : Fin V.length, CoeffAt m (p+i.val*d) V[i]

theorem Packed.snoc {d p m} {L : List (Coeff d)} {z : Coeff d} (h : Packed m p L) (w : CoeffAt m (p+L.length*d) z) :
    Packed m p (L++[z]) := by
  intro i
  change CoeffAt m (p+i.val*d) ((L++[z])[i.val])
  by_cases early : i.val<L.length
  · rw [List.getElem_append_left early]
    exact h ⟨i.val,early⟩
  · have pos : i.val=L.length := by have bound := i.isLt; simp at bound; omega
    simpa [pos,List.getElem_append_right (by omega : L.length≤i.val)] using w

theorem Packed.keep {d a b p D} {L : List (Coeff d)} (h : Packed a p L) (fr : SameOutside D a b)
    (safe : ∀ i∈words p (L.length*d),i∉D) : Packed b p L := by
  intro i
  apply (h i).untouched fr
  intro j
  apply safe
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at bound
  simp [words]; have := j.isLt; omega

namespace Enum

def emitted {d} (A : Table d) (k : ℕ) := (A.toList.take k).filterMap fun e => e.map Prod.fst
@[simp] theorem emitted_full {d} (A : Table d) : emitted A A.size=tableValues A := by unfold emitted tableValues; rw [show A.size=A.toList.length from rfl,List.take_length]
theorem emitted_next {d} (A : Table d) (i : Fin A.size) :
    emitted A (i.val+1)=emitted A i.val++((A[i].map Prod.fst).toList) := by
  unfold emitted
  rw [List.take_succ_eq_append_getElem (by simpa using i.isLt : i.val<A.toList.length),List.filterMap_append]
  change _=emitted A i.val++((A[i.val].map Prod.fst).toList)
  cases e : A[i.val] <;> simp [e,emitted]
theorem emitted_bound {d} (A : Table d) (k : ℕ) : (emitted A k).length≤k := by
  exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

end Enum
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
