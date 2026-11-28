import LinftySVP.Layered.Impl.Merge.Ports

/-! Splitting and rejoining the real parent and guard windows. The saved slice
covers the register spill and the in-place index up to the backlink. Unused
cells carry their actual old contents through the call. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Frame
open Algorithm Structured Model Kit

def Stored (m : Memory) (p : ℕ) (xs : List ℤ) := ∀ i (hi : i < xs.length), m (p+i) = xs[i]

private theorem stored_array {m p xs} (h : Stored m p xs) :
    IsArray p xs (Heap.slice (cellRange p xs.length) m) := by
  apply Heap.slice_congr
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have ix : i < xs.length := by omega
  simpa [ix] using h i ix

private theorem array_stored {m p xs} (h : holds (IsArray p xs) m) : Stored m p xs :=
  fun _ hi => holds_read h (fun _ own => array_value own hi)

private theorem stored_update {m p xs} (hp : 0 < p) (z : ℤ) :
    Stored (m.update 0 z) p xs ↔ Stored m p xs := by
  unfold Stored
  simp [Finsupp.update_apply,Nat.ne_of_gt hp]

def start {a : Input} (p : Request a .merge) (w : Window) := w.ptr+p.payload.length+1

private theorem swapBase (w c : Window) (m : Memory) :
    Function.update (Heap.slice (footprint w) m) 0 (some (c.ptr : ℤ)) =
      Heap.slice (footprint w) (m.update 0 c.ptr) := by
  funext i
  by_cases h : i = 0 <;> simp [Heap.slice,footprint,Finsupp.update_apply,h]

end LinftySVP.Layered.Main.Impl.Merge.Frame
