import LinftySVP.Layered.Impl.Basic.Emit
import LinftySVP.Layered.Impl.Merge.InputSize
import LinftySVP.Layered.Impl.Merge.Addresses

/-! Where the words of the caller's seeded packet live: the basis, the tree
depth, the number of scales, the scales and the initial incumbent. Also the
room of the spill page left above the longest saved log. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

theorem stored_take {m : Memory} {p : ℕ} {xs : List ℤ} (h : Stored m p xs) (k : ℕ) :
    Stored m p (xs.take k) := by
  intro i hi
  rw [List.getElem_take]
  exact h i (by (simp at hi; omega))

theorem stored_drop {m : Memory} {p : ℕ} {xs : List ℤ} (h : Stored m p xs) (k : ℕ) :
    Stored m (p+k) (xs.drop k) := by
  intro i hi
  rw [List.getElem_drop,show p+k+i = p+(k+i) by omega]
  exact h _ (by (simp at hi; omega))

theorem stored_scale {m : Memory} : ∀ (ls : List ℚ) (p j : ℕ), j < ls.length →
    Stored m p (ls.flatMap wordsQ) → Stored m (p+2*j) (wordsQ (ls.getD j 0))
  | [], _, _, h, _ => absurd h (by simp)
  | q :: qs, p, 0, _, h => by
    simp only [List.flatMap_cons] at h
    simpa using (stored_append.mp h).1
  | q :: qs, p, j+1, hj, h => by
    simp only [List.flatMap_cons] at h
    have tail := stored_scale qs (p+(wordsQ q).length) j (by simp at hj; omega) (stored_append.mp h).2
    simp only [List.getD_cons_succ]
    rwa [show p+2*(j+1) = p+(wordsQ q).length+2*j by simp [wordsQ]; ring]

theorem seeded_split (a : Input) : ∃ q hh nn : ℤ, seeded a = wordsB a.B ++
    ((treeDepth a.n : ℤ) :: q :: hh :: nn :: ((grid a).length : ℤ) ::
      ((grid a).flatMap wordsQ ++ wordsV (initial a.B a.valid).val)) := by
  simp only [seeded,ctx,configWords,parameters,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,_,_,rfl⟩

/-- The seeded packet read from raw memory at `P`. -/
structure SeededAt (a : Input) (m : Memory) (P : ℕ) : Prop where
  head : m P = ((seeded a).length : ℤ)
  dim : m (P+1) = a.n
  basis : Stored m (P+1) (wordsB a.B)
  entries : Stored m (P+2) (Merge.InputSize.words a)
  depth : m (P+2*(a.n*a.n)+2) = treeDepth a.n
  count : m (P+2*(a.n*a.n)+6) = (grid a).length
  scales : Stored m (P+2*(a.n*a.n)+7) ((grid a).flatMap wordsQ)
  start : Stored m (P+2*(a.n*a.n)+7+2*(grid a).length) (wordsV (initial a.B a.valid).val)

theorem seededAt {a : Input} {m : Memory} {P : ℕ}
    (h : Stored m P (((seeded a).length : ℤ) :: seeded a)) : SeededAt a m P := by
  obtain ⟨hd,rest⟩ := stored_cons.mp h
  obtain ⟨q,hh,nn,eq⟩ := seeded_split a
  rw [eq] at rest
  obtain ⟨basis,rest⟩ := stored_append.mp rest
  have entries := basis
  rw [Merge.InputSize.basis] at entries
  obtain ⟨dim,entries⟩ := stored_cons.mp entries
  rw [wordsB_length] at rest
  obtain ⟨d,rest⟩ := stored_cons.mp rest
  obtain ⟨_,rest⟩ := stored_cons.mp rest
  obtain ⟨_,rest⟩ := stored_cons.mp rest
  obtain ⟨_,rest⟩ := stored_cons.mp rest
  obtain ⟨cnt,rest⟩ := stored_cons.mp rest
  obtain ⟨sc,init⟩ := stored_append.mp rest
  rw [scaleWords_length] at init
  have e1 : P+1+(1+2*a.n*a.n) = P+2*(a.n*a.n)+2 := by ring
  have e2 : P+1+(1+2*a.n*a.n)+1+1+1+1 = P+2*(a.n*a.n)+6 := by ring
  have e3 : P+1+(1+2*a.n*a.n)+1+1+1+1+1 = P+2*(a.n*a.n)+7 := by ring
  rw [e1] at d
  rw [e2] at cnt
  rw [e3] at sc init
  exact ⟨hd,dim,basis,entries,d,cnt,sc,init⟩

/-- The scale of the current iteration, inside the caller's packet. -/
theorem SeededAt.scale {a : Input} {m : Memory} {w : Window} (h : SeededAt a m w.ptr) {rem : ℕ}
    (pos : 0 < rem) (le : rem ≤ (grid a).length) :
    Stored m (scalePtr a w rem) (wordsQ (scaleOf a rem)) := by
  have := stored_scale (grid a) _ ((grid a).length-rem) (by omega) h.scales
  unfold scalePtr scaleOf
  rwa [show w.ptr+2*a.n*a.n+7+2*((grid a).length-rem) = w.ptr+2*(a.n*a.n)+7+2*((grid a).length-rem)
    by ring]

theorem seeded_length' (a : Input) :
    (seeded a).length = 6+2*(a.n*a.n)+2*(grid a).length+2*a.n := by
  rw [seeded_length,Nat.mul_assoc]

/-- The spill page has room for the header, the incumbent and the longest log. -/
theorem page_room (a : Input) : 6+2*a.n+logCap a ≤ page a.n a.S := by
  have h := packet_capacity a.n a.S
  simp only [packetPadding,bootstrapWords,Nat.add_mul,Nat.mul_assoc] at h
  unfold logCap
  omega

end LinftySVP.Layered.Main.Impl.Basic
