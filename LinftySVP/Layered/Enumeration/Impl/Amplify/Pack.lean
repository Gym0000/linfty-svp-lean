import LinftySVP.Layered.Enumeration.Impl.Amplify.PacketBlocks

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Leaf

structure HeaderArgs (w c : Window) (xs : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = c.hi
  ptr : m 7 = c.ptr
  zero : m 8 = 0
  one : m 13 = 1
  length : m 21 = xs.length

theorem fill_header {W w c : Window} {m : Memory} {xs : List ℤ}
    (lt : w.ptr ≤ c.ptr) (same : c.hi = w.hi) (high : w.hi ≤ W.hi)
    (fit : c.ptr+xs.length+1 ≤ c.hi) (reg : HeaderArgs w c xs m)
    (data : Copy.Stored m (c.ptr+1) xs) :
    let u := evalBlock childHeader m
    Steps W (block childHeader) m u 4 ∧
      SameOutside ({24,257,c.ptr} : Finset ℕ) m u ∧
      u 0 = w.ptr ∧ u 7 = c.ptr ∧ u 8 = 0 ∧
      PacketData c xs (u.update 0 c.ptr) := by
  have cRoom := fit.trans (same ▸ high)
  obtain ⟨run,fr,hdr,b⟩ := childHeader_path c.above cRoom reg.ptr reg.brk reg.one reg.length
  let u := evalBlock childHeader m
  have lo := c.above
  have stable (i : ℕ) (h : i ≤ 13 ∨ c.ptr < i) : u i = m i :=
    fr i (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  refine ⟨run,fr,(stable 0 (Or.inl (by decide))).trans reg.base,
    (stable 7 (Or.inl (by decide))).trans reg.ptr,(stable 8 (Or.inl (by decide))).trans reg.zero,?_⟩
  refine ⟨by simp, ?_,?_,?_,fit,?_,?_⟩
  · simpa [Finsupp.update_apply] using (stable 1 (Or.inl (by decide))).trans reg.brk
  · simpa [Finsupp.update_apply] using (stable 2 (Or.inl (by decide))).trans reg.top
  · simpa [Finsupp.update_apply] using b
  · rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact hdr
  · intro i hi
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact (stable _ (Or.inr (by omega))).trans (data i hi)

theorem header_writes {w c : Window} {xs : List ℤ} (lo : w.ptr ≤ c.ptr) (same : c.hi = w.hi)
    (fit : c.ptr+xs.length+1 ≤ c.hi) : ({24,257,c.ptr} : Finset ℕ) ⊆ footprint w := by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact regs_subset _ (by decide)
  · exact regs_subset _ (by decide)
  · exact packet_cell lo (by omega)

theorem stored_cons {m : Memory} {b : ℕ} {x : ℤ} {xs : List ℤ}
    (head : m b = x) (tail : Copy.Stored m (b+1) xs) :
    Copy.Stored m b (x :: xs) := by
  intro i h
  cases i with
  | zero => exact (by simp only [Nat.add_zero,List.getElem_cons_zero]; exact head)
  | succ i =>
    simpa only [List.getElem_cons_succ, Nat.succ_eq_add_one,
      show b+(i+1) = b+1+i by omega] using tail i (by simp only [List.length_cons] at h; omega)

theorem stored_tail {m : Memory} {b : ℕ} {x : ℤ} {xs : List ℤ}
    (h : Copy.Stored m b (x :: xs)) : Copy.Stored m (b+1) xs := by
  intro i hi
  change m (b+1+i) = _
  rw [show b+1+i = b+(i+1) by omega]
  exact h (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)

theorem stored_keep {D : Finset ℕ} {m u : Memory} {b : ℕ} {xs : List ℤ}
    (fr : SameOutside D m u) (h : Copy.Stored m b xs)
    (off : ∀ i < xs.length, b+i ∉ D) :
    Copy.Stored u b xs :=
  fun i hi => (fr _ (off i hi)).trans (h i hi)

end LinftySVP.Layered.Enumeration.Impl.Amplify
