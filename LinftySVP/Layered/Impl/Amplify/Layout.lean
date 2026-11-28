import LinftySVP.Layered.Impl.Amplify.Code

/-! Addresses and word bounds of the C13 frame. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

theorem wordsV_len {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem wordsB_len (a : Input) : (wordsB a.B).length = 1+2*(a.n*a.n) := by
  rw [Merge.InputSize.basis,List.length_cons,Merge.InputSize.length]; omega

/-- The parent request of every round. -/
abbrev amp (a : Input) : Request a .amplify := .amplify
abbrev len (a : Input) := (seeded a).length
abbrev levels (a : Input) := treeDepth a.n+26
def gap (a : Input) (w : Window) := w.ptr+len a+1
def child (a : Input) (w : Window) : Window := childWindow (amp a) w 1
def target (a : Input) := (a.n+2)^a.n

theorem gap_eq (a : Input) (w : Window) : gapStart (amp a) w = gap a w := rfl
theorem child_ptr (a : Input) (w : Window) : (child a w).ptr = gap a w+page a.n a.S := by
  simp [child,childWindow,Window.atOffset,gap,len,Request.payload]
theorem child_hi (a : Input) (w : Window) : (child a w).hi = w.hi := by
  unfold child childWindow Window.atOffset; rfl

theorem page_pos (a : Input) : 0 < page a.n a.S := by unfold page pageFactor; positivity

theorem len_split (a : Input) : seeded a = wordsB a.B ++ (configWords (parameters a.B a.valid.1) ++
    wordsV (initial a.B a.valid).val) := by
  simp [seeded,ctx,List.append_assoc]

theorem len_ge (a : Input) : 1+2*(a.n*a.n)+2*a.n ≤ len a := by
  have h := congrArg List.length (len_split a)
  simp only [List.length_append,wordsB_len,wordsV_len] at h
  change len a = _ at h
  omega

/-- Payload words are machine words of every window holding the request. -/
theorem payload_word {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) {z : ℤ}
    (hz : bits z ≤ payloadBits a) : bits z ≤ (w.env 0).width :=
  hz.trans ((payload_fits_word a).trans (fit.trans (by simp [Window.env]; omega)))

theorem seeded_word {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) {z : ℤ}
    (hz : z ∈ seeded a) : bits z ≤ (w.env 0).width :=
  payload_word fit (seeded_bits a hz)

theorem bits_of_lt {z : ℤ} {k : ℕ} (h : z.natAbs < 2^k) : bits z ≤ k :=
  Nat.size_le.mpr h

theorem small_width (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) :
    a.n*(a.n+2)+2 ≤ (w.env 0).width := by
  have b : (a.n+2)^2 ≤ (a.n+a.S+payloadBits a+2)^6 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have : a.n*(a.n+2)+2 ≤ stdWidth a := by
    unfold stdWidth; nlinarith
  exact this.trans (fit.trans (by simp [Window.env]; omega))

theorem pow_bound (a : Input) {i : ℕ} (hi : i ≤ a.n) : (a.n+2)^i < 2^(a.n*(a.n+2)) := by
  calc (a.n+2)^i ≤ (a.n+2)^a.n := Nat.pow_le_pow_right (by omega) hi
    _ < (2^(a.n+2))^a.n := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by have := a.valid.1; omega)
    _ = 2^(a.n*(a.n+2)) := by rw [← pow_mul, Nat.mul_comm]

theorem target_pos (a : Input) : 0 < target a := by unfold target; positivity

/-- Every integer of absolute value at most `2X` is a word. -/
theorem target_word (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) {z : ℤ}
    (hz : z.natAbs ≤ 2*target a) : bits z ≤ (w.env 0).width := by
  have hX := pow_bound a (le_refl a.n)
  have : z.natAbs < 2^(a.n*(a.n+2)+2) := by
    rw [pow_add]; unfold target at hz; omega
  exact (bits_of_lt this).trans (small_width a fit)

theorem power_width (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) {v : ℕ} (hv : v ≤ a.n+2)
    {i : ℕ} (hi : i ≤ a.n) : (v^i).size ≤ (w.env 0).width := by
  have q : v^i < 2^(a.n*(a.n+2)) := (Nat.pow_le_pow_left hv i).trans_lt (pow_bound a hi)
  exact (Nat.size_le.mpr (q.trans (Nat.pow_lt_pow_right (by decide) (by omega)))).trans (small_width a fit)

/-- `j ≤ R` and `2^j < X` exactly when `j < R = repetitions n`. -/
theorem guard_iff (a : Input) (j : ℕ) : 2^j < target a ↔ j < Amplification.repetitions a.n := by
  rw [Amplification.repetitions_eq_clog]
  exact (Nat.lt_clog_iff_pow_lt (by decide)).symm

theorem power_le (a : Input) {j : ℕ} (hj : j ≤ Amplification.repetitions a.n) : 2^j ≤ 2*target a := by
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · have := target_pos a; simp; omega
  · have h := (guard_iff a (j-1)).mpr (by omega)
    have e : 2^j = 2*2^(j-1) := by rw [← pow_succ']; congr 1; omega
    omega

/-- Sizes of the parent and its window. -/
structure Frame (a : Input) (w : Window) : Prop where
  sz : sized w a (levels a) (seeded a)

namespace Frame
variable {a : Input} {w : Window} (f : Frame a w)
include f

theorem room : gap a w+(levels a)*page a.n a.S ≤ w.hi := by
  have h := f.sz.1; unfold gap; omega

omit f in
theorem two_pages (a : Input) : 2*page a.n a.S ≤ levels a*page a.n a.S :=
  Nat.mul_le_mul_right _ (show 2 ≤ levels a from Nat.le_add_left_of_le (by decide))

theorem fit : stdWidth a ≤ w.width := f.sz.2

theorem child_room : (child a w).ptr+len a+1 ≤ w.hi := by
  have h := f.room
  have r := (Request.basic : Request a .basic).room trivial
  change len a+1 ≤ page a.n a.S at r
  rw [child_ptr]
  have := two_pages a
  omega

theorem update_room {b : Candidate a.B} {v : Vec a.n} :
    (child a w).ptr+(Request.update b v : Request a .candidate).payload.length+1 ≤ w.hi := by
  have h := f.room
  have r := (Request.update b v : Request a .candidate).room trivial
  rw [child_ptr]
  have := two_pages a
  omega

omit f in
theorem gap_room : gap a w+3+2*a.n < (child a w).ptr-1 := by
  have r := (Request.update (initial a.B a.valid) (initial a.B a.valid).val :
    Request a .candidate).room trivial
  have r' : 2*(a.n*a.n)+4*a.n+3 ≤ page a.n a.S := by
    simp only [Request.payload,List.length_append,List.length_cons,List.length_nil,wordsB_len,
      wordsV_len] at r
    omega
  have e := child_ptr a w
  have n1 := a.valid.1
  omega

omit f in
theorem gap_lt : gap a w < (child a w).ptr := by have := gap_room (a := a) (w := w); omega
theorem child_le : (child a w).ptr ≤ w.hi := by have := f.child_room; omega

end Frame

end LinftySVP.Layered.Main.Impl.Amplify
