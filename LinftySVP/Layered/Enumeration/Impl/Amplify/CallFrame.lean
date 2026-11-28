import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Leaf

/-- The child inherits the local limit and width, and starts just after
the parent packet, spill words, and backlink. -/
def childWindow (w : Window) (parent saved : ℕ) : Window :=
  ⟨w.ptr+parent+1+saved+1,w.hi,w.width,by have := w.above; omega⟩

theorem array_slice {b : ℕ} {xs : List ℤ} {m : Memory} (h : Copy.Stored m b xs) :
    IsArray b xs (Heap.slice (cellRange b xs.length) m) := by
  apply Heap.slice_congr
  intro i hi
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  have eq := h (i-b) (by omega)
  rw [Nat.add_sub_of_le lo] at eq
  rwa [List.getElem?_eq_getElem (by omega),Option.getD_some]

theorem array_stored {b : ℕ} {xs : List ℤ} {m : Memory} (h : holds (IsArray b xs) m) :
    Copy.Stored m b xs :=
  fun _ hi => holds_read h (fun _ own => array_value own hi)

theorem domain_slice (d : Finset ℕ) (m : ℕ → ℤ) : HasDomain (Heap.slice d m) d := by
  intro i
  by_cases hi : i ∈ d <;> simp [Heap.slice,hi]

theorem sep_domain {P Q : HProp} {D E : Finset ℕ}
    (p : ∀ h, P h → HasDomain h D) (q : ∀ h, Q h → HasDomain h E)
    {h : Heap} (hh : (P ∗ Q) h) : HasDomain h (D ∪ E) := by
  obtain ⟨l,r,hl,hr,_,eq⟩ := hh
  intro i
  rw [Finset.mem_union,← p l hl i,← q r hr i,eq]
  cases x : l i <;> cases y : r i <;> simp [x,y]

theorem callFrame_domain (w : Window) (parent saved : List ℤ) {h : Heap}
    (f : Image.callFrame w (childWindow w parent.length saved.length) parent saved h) :
    HasDomain h (Finset.Ico w.ptr (childWindow w parent.length saved.length).ptr) := by
  let c := childWindow w parent.length saved.length
  let p := w.ptr + parent.length + 1
  let D := cellRange w.ptr (parent.length+1)
  let E := cellRange p saved.length
  let B : Finset ℕ := {c.ptr-1}
  have ar (b : ℕ) (xs : List ℤ) (r : Heap) (arr : IsArray b xs r) :
      HasDomain r (cellRange b xs.length) := arr.symm ▸ domain_slice _ _
  have pt (r : Heap) (h : ((c.ptr-1) ↦ₕ (w.ptr : ℤ)) r) : HasDomain r B :=
    h.symm ▸ domain_slice _ _
  have df : HasDomain h (D ∪ (E ∪ B)) :=
    sep_domain (ar _ ((parent.length : ℤ) :: parent)) (fun _ hg => sep_domain (ar p saved) pt hg) f
  have eq : D ∪ (E ∪ B) = Finset.Ico w.ptr c.ptr := by
    ext i
    simp only [D,E,B,p,c,cellRange,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,childWindow]
    omega
  rw [eq] at df
  exact df

theorem callFrame_slice {w : Window} {parent saved : List ℤ} {m : Memory}
    (p : Copy.Stored m w.ptr ((parent.length : ℤ)::parent))
    (spill : Copy.Stored m (w.ptr+parent.length+1) saved)
    (link : m ((childWindow w parent.length saved.length).ptr-1) = w.ptr) :
    let c := childWindow w parent.length saved.length
    Image.callFrame w c parent saved (Heap.slice (Finset.Ico w.ptr c.ptr) m) := by
  let c := childWindow w parent.length saved.length
  let base := w.ptr+parent.length+1
  let D := cellRange w.ptr (parent.length+1)
  let E := cellRange base saved.length
  let B : Finset ℕ := {c.ptr-1}
  have eq : D ∪ (E ∪ B) = Finset.Ico w.ptr c.ptr := by
    ext i
    simp only [D,E,B,base,c,cellRange,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,childWindow]
    omega
  change Image.callFrame w c parent saved (Heap.slice (Finset.Ico w.ptr c.ptr) m)
  rw [← eq]
  refine slice_sep ?_ (array_slice p) (slice_sep ?_ (array_slice spill) ?_)
  · apply Finset.disjoint_left.mpr
    simp only [D,E,B,base,c,cellRange,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,childWindow]
    omega
  · apply Finset.disjoint_left.mpr
    simp only [E,B,base,c,cellRange,Finset.mem_Ico,Finset.mem_singleton,childWindow]
    omega
  · exact Heap.slice_congr (by intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact link)

theorem child_split {w : Window} {parent saved : ℕ}
    (h : (childWindow w parent saved).ptr ≤ w.hi) :
    let c := childWindow w parent saved
    footprint c ∪ Finset.Ico w.ptr c.ptr = footprint w ∧
      Disjoint (footprint c) (Finset.Ico w.ptr c.ptr) := by
  let c := childWindow w parent saved
  change c.ptr ≤ w.hi at h
  change footprint c ∪ Finset.Ico w.ptr c.ptr = footprint w ∧
    Disjoint (footprint c) (Finset.Ico w.ptr c.ptr)
  have wlo := w.above
  have clo := c.above
  have same : c.hi = w.hi := rfl
  have le : w.ptr ≤ c.ptr := by
    change w.ptr ≤ w.ptr+parent+1+saved+1
    omega
  refine ⟨?_,?_⟩
  · ext i
    simp only [footprint,same,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  · apply Finset.disjoint_left.mpr
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega

private theorem slice_update_zero (d : Finset ℕ) (h0 : 0 ∈ d) (m : Memory) (x : ℤ) :
    Function.update (Heap.slice d m) 0 (some x) = Heap.slice d (m.update 0 x) := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [Heap.slice,h0]
  · simp [Heap.slice,Finsupp.update_apply,Function.update_of_ne h,h]

theorem staged_slice {a : Input} {w : Window} {parent saved xs : List ℤ} {m : Memory} {levels : ℕ}
    (base : m 0 = w.ptr)
    (cur : m 7 = (childWindow w parent.length saved.length).ptr) (zero : m 8 = 0)
    (stable : Copy.Stored m w.ptr ((parent.length : ℤ)::parent))
    (spill : Copy.Stored m (w.ptr+parent.length+1) saved)
    (link : m ((childWindow w parent.length saved.length).ptr-1) = w.ptr)
    (child : PacketData (childWindow w parent.length saved.length) xs
      (m.update 0 (childWindow w parent.length saved.length).ptr))
    (size : sized (childWindow w parent.length saved.length) a levels xs) :
    let c := childWindow w parent.length saved.length
    staged w c (localPre c a levels xs ∗ Image.callFrame w c parent saved)
      (Heap.slice (footprint w) m) := by
  let c := childWindow w parent.length saved.length
  let t := m.update 0 c.ptr
  have hrs (i : ℕ) (hi : i < 258) : i ∈ footprint w :=
    regs_subset _ (Finset.mem_range.mpr hi)
  have wlow := w.above
  have wb : Copy.Stored t w.ptr ((parent.length : ℤ)::parent) := by
    intro i hi
    change (m.update 0 c.ptr) (w.ptr+i) = _
    rw [Finsupp.update_apply,if_neg (show w.ptr+i ≠ 0 by omega)]
    exact stable i hi
  have ws : Copy.Stored t (w.ptr+parent.length+1) saved := by
    intro i hi
    simpa [t,Finsupp.update_apply,show w.ptr+parent.length+1+i ≠ 0 by omega] using spill i hi
  have wk : t (c.ptr-1) = w.ptr := by
    simpa [t,Finsupp.update_apply,show c.ptr-1 ≠ 0 by have := c.above; omega] using link
  have hr : c.ptr+xs.length+1 ≤ w.hi := child.room
  have ch : c.ptr ≤ w.hi := by omega
  have geom := child_split (w := w) (parent := parent.length) (saved := saved.length) ch
  refine ⟨by simp [Heap.slice,hrs 7 (by decide),cur],by simp [Heap.slice,hrs 8 (by decide),zero],
    by simp [Heap.slice,hrs 0 (by decide),base],?_⟩
  rw [slice_update_zero _ (hrs 0 (by decide)),← geom.1]
  exact slice_sep geom.2 ⟨size,child.packet⟩ (callFrame_slice wb ws wk)

end LinftySVP.Layered.Enumeration.Impl.Amplify
