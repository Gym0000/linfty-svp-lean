import LinftySVP.Layered.Triple

/-! Array representations and readback for concrete heap slices. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured

theorem sep_get_left {P Q : HProp} {h : Heap} {a : ℕ} {z : ℤ}
    (hs : (P ∗ Q) h) (get : ∀ l, P l → l a = some z) : h a = some z := by
  obtain ⟨l,r,hl,_,_,rfl⟩ := hs
  simp [get l hl]

theorem slice_sep {P Q : HProp} {d₁ d₂ : Finset ℕ} {v : ℕ → ℤ}
    (hd : Disjoint d₁ d₂) (hp : P (Heap.slice d₁ v)) (hq : Q (Heap.slice d₂ v)) :
    (P ∗ Q) (Heap.slice (d₁ ∪ d₂) v) := by
  refine ⟨_,_,hp,hq,?_,funext fun a => ?_⟩
  · intro a
    by_cases ha : a ∈ d₁
    · exact Or.inr (by simp [Heap.slice,Finset.disjoint_left.mp hd ha])
    · exact Or.inl (by simp [Heap.slice,ha])
  · by_cases ha : a ∈ d₁ <;> simp [Heap.slice,ha]

theorem entails_refl {P : HProp} : P ⊢ₕ P := fun _ h => h

theorem slice_empty (v : ℕ → ℤ) : Heap.slice ∅ v = fun _ => none := by
  funext a
  simp [Heap.slice]

theorem Heap.slice_congr {d : Finset ℕ} {v w : ℕ → ℤ} (read : ∀ a ∈ d, v a = w a) :
    Heap.slice d v = Heap.slice d w := by
  funext a
  by_cases ha : a ∈ d <;> simp [Heap.slice,ha,read]

theorem sum_abs_le (xs : List ℤ) (B : ℕ) (bound : ∀ z ∈ xs, z.natAbs ≤ B) :
    xs.sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    calc
      (a :: xs).sum.natAbs ≤ a.natAbs + xs.sum.natAbs := Int.natAbs_add_le _ _
      _ ≤ B + xs.length * B :=
        Nat.add_le_add (bound a (by simp)) (ih (fun z hz => bound z (by simp [hz])))
      _ = (a :: xs).length * B := by simp [Nat.succ_mul,Nat.add_comm]

end LinftySVP.Layered
