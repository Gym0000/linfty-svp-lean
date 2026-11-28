import LinftySVP.Layered.Impl.Amplify.Layout

/-! Memory facts at the boundaries of the C13 loop. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

abbrev R (a : Input) := Amplification.repetitions a.n

/-- The parent's live words in the gap. -/
structure Slots (a : Input) (w : Window) (j : ℕ) (b : Candidate a.B) (m : Memory) : Prop where
  child : m (gap a w) = (child a w).ptr
  target : m (gap a w+1) = target a
  power : m (gap a w+2) = ((2^j : ℕ) : ℤ)
  best : Stored m (gap a w+3) (wordsV b.val)

/-- The loop head after `j` rounds with incumbent `b`. -/
structure Head (a : Input) (w : Window) (j : ℕ) (b : Candidate a.B) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  guard : m 4 = (target a : ℤ)-((2^j : ℕ) : ℤ)
  input : Stored m w.ptr ((len a : ℤ)::seeded a)
  slots : Slots a w j b m

theorem stored_cons {m : Memory} {p : ℕ} {z : ℤ} {zs : List ℤ} :
    Stored m p (z::zs) ↔ m p = z ∧ Stored m (p+1) zs := by
  constructor
  · intro h
    have h0 := h 0 (by simp)
    rw [Nat.add_zero] at h0
    refine ⟨h0,fun i hi => ?_⟩
    have := h (i+1) (by simpa using hi)
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using this
  · rintro ⟨h0,h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using this

theorem stored_append {m : Memory} {p : ℕ} {xs ys : List ℤ} :
    Stored m p (xs++ys) ↔ Stored m p xs ∧ Stored m (p+xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (xs.length+i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1,h2⟩ i hi
    by_cases lt : i < xs.length
    · rw [List.getElem_append_left lt]; exact h1 i lt
    · have := h2 (i-xs.length) (by simp at hi; omega)
      rw [List.getElem_append_right (by omega)]
      rwa [show p+xs.length+(i-xs.length) = p+i by omega] at this

theorem stored_keep {m u : Memory} {p : ℕ} {xs : List ℤ} (h : Stored m p xs)
    (same : ∀ i < xs.length, u (p+i) = m (p+i)) : Stored u p xs :=
  fun i hi => (same i hi).trans (h i hi)

theorem stored_outside {m u : Memory} {p : ℕ} {xs : List ℤ} {d : Finset ℕ} (h : Stored m p xs)
    (same : SameOutside d m u) (out : ∀ i < xs.length, p+i ∉ d) : Stored u p xs :=
  stored_keep h (fun i hi => same _ (out i hi))

theorem len_pos (a : Input) : 0 < (seeded a).length := by
  have := len_ge a; change _ ≤ (seeded a).length at this; omega

theorem seeded_head (a : Input) : (seeded a)[0]'(len_pos a) = a.n := by
  simp only [len_split a,Merge.InputSize.basis,List.cons_append,List.getElem_cons_zero]

/-- The input packet determines `ℓ` and `n` at its first two cells. -/
theorem input_reads {a : Input} {w : Window} {m : Memory} (h : Stored m w.ptr ((len a : ℤ)::seeded a)) :
    m w.ptr = len a ∧ m (w.ptr+1) = a.n := by
  obtain ⟨h0,h1⟩ := stored_cons.mp h
  refine ⟨h0,?_⟩
  have := h1 0 (len_pos a)
  rw [Nat.add_zero, seeded_head] at this
  exact this

theorem input_basis {a : Input} {w : Window} {m : Memory} (h : Stored m w.ptr ((len a : ℤ)::seeded a)) :
    Stored m (w.ptr+1) (wordsB a.B) :=
  (stored_append.mp (by simpa [len_split] using (stored_cons.mp h).2)).1

theorem input_initial {a : Input} {w : Window} {m : Memory} (h : Stored m w.ptr ((len a : ℤ)::seeded a)) :
    Stored m (gap a w-2*a.n) (wordsV (initial a.B a.valid).val) := by
  have t := (stored_cons.mp h).2
  rw [len_split, ← List.append_assoc] at t
  have e := (stored_append.mp t).2
  have l := congrArg List.length (len_split a)
  simp only [List.length_append,wordsV_len] at l
  change len a = _ at l
  have : w.ptr+1+(wordsB a.B ++ configWords (parameters a.B a.valid.1)).length = gap a w-2*a.n := by
    simp only [List.length_append,gap]; omega
  rwa [this] at e

theorem gap_cells {a : Input} {w : Window} (fr : Frame a w) {x : ℕ} (hx : gap a w ≤ x)
    (hx' : x < gap a w+3+2*a.n) : x ∈ gapCells (amp a) w (child a w) := by
  have := Frame.gap_room (a := a) (w := w)
  simp only [gapCells,gap_eq,Finset.mem_Ico]
  omega

theorem slots_keep {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B} {m u : Memory}
    (h : Slots a w j b m) (same : ∀ x ∈ gapCells (amp a) w (child a w), u x = m x) : Slots a w j b u := by
  refine ⟨(same _ (gap_cells fr le_rfl (by omega))).trans h.child,
    (same _ (gap_cells fr (by omega) (by omega))).trans h.target,
    (same _ (gap_cells fr (by omega) (by omega))).trans h.power,
    stored_keep h.best (fun i hi => same _ (gap_cells fr (by omega) (by rw [wordsV_len] at hi; omega)))⟩

theorem slots_outside {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B} {m u : Memory}
    {d : Finset ℕ} (h : Slots a w j b m) (same : SameOutside d m u)
    (out : ∀ x ∈ gapCells (amp a) w (child a w), x ∉ d) : Slots a w j b u :=
  slots_keep fr h (fun x hx => same x (out x hx))

end LinftySVP.Layered.Main.Impl.Amplify
