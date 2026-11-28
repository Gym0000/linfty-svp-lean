import LinftySVP.Layered.Triple

/-!
# A runtime bump allocator
The break register owns the unused interval. Mark and release are charged register
copies. Release requires ownership of every intervening cell and preserves its bytes.
-/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Named Constructors.Resources

def Pool (brk lo hi : ℕ) : HProp := (brk ↦ₕ (lo : ℤ)) ∗ Junk lo (hi-lo) ∗ ⌜lo ≤ hi⌝

namespace Alloc

variable {V : Type}

private theorem pure_emp {φ : Prop} (h : φ) : ⌜φ⌝ = emp := by
  funext l
  exact propext ⟨And.right,fun he => ⟨h,he⟩⟩

end Alloc

private theorem sep_slices {d f : Finset ℕ} {P Q : HProp} {m : Memory} (dis : Disjoint d f)
    (hp : P (Heap.slice d m)) (hq : Q (Heap.slice f m)) : (P ∗ Q) (Heap.slice (d ∪ f) m) := by
  refine ⟨_,_,hp,hq,?_,?_⟩
  · intro a
    by_cases ha : a ∈ d
    · exact Or.inr (by simp [Heap.slice,Finset.disjoint_left.mp dis ha])
    · exact Or.inl (by simp [Heap.slice,ha])
  · funext a
    by_cases ha : a ∈ d <;> simp [Heap.slice,ha]

private theorem pack_value (d : Finset ℕ) (w : ℕ → ℤ) (a : ℕ) :
    pack d w a = if a ∈ d then w a else 0 := by
  classical
  simp [pack,Finset.sum_apply',Finsupp.single_apply]

/-- A concrete bank, separate break register, input array and free tail of arbitrary size. -/
theorem bank_pool_array {V : Type} (a : Allocation V) (base p brk k : ℕ) (v : V → ℤ)
    (xs : List ℤ) (hb : a.limit base < brk) (hp : brk < p) :
    let lo := p + xs.length
    holds (Regs a base v ∗ IsArray p xs ∗ Pool brk lo (lo+k))
      ((bankMemory a base v + arrayMemory p xs).update brk (lo : ℤ)) := by
  classical
  let lo := p + xs.length
  let B := bankFootprint a base
  let X := cellRange p xs.length
  let T := cellRange lo k
  let m := (bankMemory a base v + arrayMemory p xs).update brk (lo : ℤ)
  have small {i} (h : i ∈ B) : i ≤ a.limit base := by
    rcases Finset.mem_insert.mp h with rfl | hi
    · exact le_rfl
    · exact (Finset.mem_Ico.mp hi).2.le
  have bx : Disjoint B X := bank_range_disjoint a base p xs.length (by omega)
  have bt : Disjoint B T := bank_range_disjoint a base lo k (by dsimp [lo]; omega)
  have bb : Disjoint B {brk} := Finset.disjoint_singleton_right.mpr (fun h => (by have := small h; omega))
  have xb : Disjoint X {brk} := Finset.disjoint_singleton_right.mpr fun h => by
    have := (Finset.mem_Ico.mp h).1
    omega
  have btail : Disjoint {brk} T := Finset.disjoint_singleton_left.mpr fun h => by
    have h₁ : lo ≤ brk := (Finset.mem_Ico.mp h).1
    dsimp [lo] at h₁; omega
  have bank_value (r : V) : bankMemory a base v (a.address base r) = v r := by
    have existsReg : ∃ q, a.address base q = a.address base r := ⟨r,rfl⟩
    rw [bankMemory,pack_value,ite_eq_left (a.address_mem base r),dite_eq_left existsReg]
    exact congrArg v (a.address_injective base existsReg.choose_spec)
  have regs : Regs a base v (Heap.slice B m) := by
    refine ⟨⟨m,by simp [B,bankFootprint]⟩,?_⟩
    intro r _
    have inB : a.address base r ∈ B := Finset.mem_insert_of_mem (a.address_mem base r)
    have ne : a.address base r ≠ brk := by have := small inB; omega
    simp [Heap.slice,inB,m,Finsupp.update_apply,ne,bank_value,arrayMemory,pack_value,
      show a.address base r ∉ cellRange p xs.length from (Finset.disjoint_left.mp bx inB)]
  have array : IsArray p xs (Heap.slice X m) := by
    funext i
    by_cases hi : i ∈ X
    · have outside : i ∉ a.cells base := fun h => Finset.disjoint_left.mp bx (Finset.mem_insert_of_mem h) hi
      have ne : i ≠ brk := by have h₁ : p ≤ i := (Finset.mem_Ico.mp hi).1; omega
      simp [X] at hi
      simp [Heap.slice,X,hi,m,Finsupp.update_apply,ne,bankMemory,arrayMemory,pack_value,outside]
    · simp only [Heap.slice,show cellRange p xs.length = X from rfl,ite_eq_right hi]
  have cell : (brk ↦ₕ (lo : ℤ)) (Heap.slice {brk} m) := by
    funext i
    by_cases eqn : i = brk <;> simp [Heap.slice,eqn,m]
  change holds (Regs a base v ∗ IsArray p xs ∗ Pool brk lo (lo+k)) m
  rw [Pool,Alloc.pure_emp (Nat.le_add_right lo k),sep_emp,Nat.add_sub_cancel_left]
  exact ⟨B ∪ (X ∪ ({brk} ∪ T)),sep_slices (Finset.disjoint_union_right.mpr ⟨bx,Finset.disjoint_union_right.mpr ⟨bb,bt⟩⟩) regs
    (sep_slices (Finset.disjoint_union_right.mpr ⟨xb,(range_disjoint le_rfl)⟩) array
      (sep_slices btail cell ⟨m,rfl⟩))⟩

end LinftySVP.Layered
