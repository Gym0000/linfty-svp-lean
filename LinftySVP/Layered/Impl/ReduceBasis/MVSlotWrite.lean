import LinftySVP.Layered.Impl.ReduceBasis.MVSlotState
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
open Algorithm Structured Kit C5 ArrayKernel

theorem interval_disjoint {d p i j k : ℕ} (ij : i≠j) (off : k≤d) :
    atIndex p d i+k∉words (atIndex p d j) (d+1) := by
  rcases lt_or_gt_of_ne ij with lt|gt
  · have h := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    simp [words,atIndex]; omega
  · have h := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at h
    simp [words,atIndex]; omega

theorem At.assign {d p a b} {A : Table d} (old : At A p a) (j : Fin A.size) (z : Coeff d) (pending : Bool)
    (changed : SameOutside (Face.bankArea ∪ words (atIndex p d j.val) (d+1)) a b)
    (head : b (atIndex p d j.val)=if pending then 2 else 1)
    (coeff : ∀ i : Fin d, b (atIndex p d j.val+1+i.val)=z i) :
    At (A.setIfInBounds j.val (some (z,pending))) p b := by
  have cap := old.above
  refine ⟨cap,?_⟩
  intro i
  change State b (atIndex p d i.val) ((A.setIfInBounds j.val (some (z,pending)))[i.val])
  have h : i.val<A.size := by simpa using i.isLt
  have atOld := old.entries ⟨i.val,h⟩
  by_cases eq : i.val=j.val
  · rw [Array.getElem_setIfInBounds h,if_pos eq.symm]
    simpa [eq,State] using And.intro head coeff
  · rw [Array.getElem_setIfInBounds h,if_neg (Ne.symm eq)]
    have preserve (k : ℕ) (low : k≤d) := changed (atIndex p d i.val+k) (by
      have sep := interval_disjoint (p := p) eq low
      have upper : 257<atIndex p d i.val+k := by simp [atIndex]; omega
      simp [Face.bankArea,sep]; omega)
    have headEq : b (atIndex p d i.val)=a (atIndex p d i.val) := by simpa using preserve 0 (Nat.zero_le d)
    cases e : A[i.val] with
    | none =>
      change State a (atIndex p d i.val) A[i.val] at atOld
      rw [e] at atOld
      exact headEq.trans atOld
    | some data =>
      obtain ⟨w,tag⟩ := data
      change State a (atIndex p d i.val) A[i.val] at atOld
      rw [e] at atOld
      refine ⟨headEq.trans atOld.1,?_⟩
      intro x
      have same := preserve (1+x.val) (by have := x.isLt; omega)
      exact (by simpa [Nat.add_assoc] using same : b (atIndex p d i.val+1+x.val)=a _).trans (atOld.2 x)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
