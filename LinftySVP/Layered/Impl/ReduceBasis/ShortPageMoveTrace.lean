import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSlideWidths
import LinftySVP.Layered.Impl.ReduceBasis.SlideInnerPrefix

/-! Preserve the actual transform and column-height allowance at each
recorded move, including a dual query whose proposed move is discarded. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open C5 FasterSVP.GDD26 Preprocessing
open private C5.SlideState C5.SlideState.mono C5.move_columns C5.input_columns
  from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

def MoveRecord {m d} (o : Oracle) (B : Mat m d) (cap : ℕ) (q : Query) : Prop :=
  ∃ (V : Change d) (i r : ℕ) (dual : Bool), C5.SlideState B V cap ∧ i+r ≤ d ∧
    q = SlideHistory.record o (SlideHistory.selected B V i r dual)

private theorem record_at {m d b cap} (o : Oracle) (B : Mat m d) (U : Change d) (i r : ℕ) (dual : Bool)
    (st : C5.SlideState B U b) (le : b ≤ cap) (inside : i+r ≤ d) {q : Query}
    (hq : q ∈ (moveAt o B U i r dual).calls) : MoveRecord o B cap q := by
  rw [SlideHistory.moveAt_calls,List.mem_singleton] at hq
  exact ⟨U,i,r,dual,C5.SlideState.mono st le,inside,hq⟩

private theorem sweep_records {m d k b cap} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (U : Change d)
    (st : C5.SlideState B U b) (room : b+(d+2)*(2*d+1) ≤ cap) :
    ∀ Q ∈ (primalSweep o B k U).calls, MoveRecord o B cap Q := by
  let n := d-k
  let t := 2*d+1
  let f (V : Change d) (i : ℕ) := moveAt o B V (n+i) (d-(n+i)) false
  have advance (V : Change d) (c i r : ℕ) (s : C5.SlideState B V c)
      (atEnd : i+r ≤ d) (pos : 0<r) (len : r≤k) :
      C5.SlideState B (moveAt o B V i r false).out (c+t) :=
    ⟨C5.moveAt_unit o B V s.1 atEnd false,
      C5.move_columns o B rank V s.1 s.2 i r atEnd pos len ex false⟩
  have each (L : List ℕ) (ix : ∀ i∈L, i < max (k-1) n-n+1) (V : Change d)
      (c : ℕ) (s : C5.SlideState B V c) (credit : c+L.length*t ≤ cap) :
      ∀ Q ∈ (L.foldlM f V).calls, MoveRecord o B cap Q := by
    induction L generalizing V c with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons i L ih =>
      have ii := ix i List.mem_cons_self
      have len : d-(n+i)≤k := by dsimp [n]; omega
      simp only [List.length_cons,Nat.succ_mul] at credit
      intro Q hit
      change Q ∈ (f V i).calls++(L.foldlM f (f V i).out).calls at hit
      rcases List.mem_append.mp hit with now|later
      · exact record_at o B V (n+i) _ false s (by omega) (by omega) now
      · exact ih (fun j hj => ix j (List.mem_cons_of_mem _ hj)) _ _ (advance V c (n+i) _ s (by omega) (by omega) len) (by omega) Q later
  let L := List.range (max (k-1) n-n+1)
  let h := moveAt o B U 0 n false
  have len : L.length ≤ d+1 := by simp only [L,List.length_range,n]; omega
  have used := Nat.mul_le_mul_right t len
  have cap' : b+t+L.length*t ≤ cap := by
    change b+(d+2)*t ≤ cap at room
    rw [show d+2=(d+1)+1 from rfl,Nat.succ_mul] at room
    omega
  intro Q hit
  rw [primalSweep] at hit
  change Q ∈ h.calls++(L.foldlM f h.out).calls at hit
  rcases List.mem_append.mp hit with now|later
  · exact record_at o B U 0 n false st (by omega) (by dsimp [n]; omega) now
  · exact each L (fun _ hi => List.mem_range.mp hi) _ _
      (advance U b 0 n st (by dsimp [n]; omega) (by dsimp [n]; omega) hk) cap' Q later

private theorem tour_records {m d k b cap} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (U : Change d)
    (st : C5.SlideState B U b) (room : b+(d+3)*(2*d+1) ≤ cap) :
    ∀ Q ∈ (tour o B k U).calls, MoveRecord o B cap Q := by
  intro Q hit
  rw [SlideHistory.tour_calls] at hit
  have sub := Nat.mul_le_mul_right (2*d+1) (show d+2 ≤ d+3 by omega)
  rcases List.mem_append.mp hit with sweep|last
  · exact sweep_records o B rank hq hk ex U st (by omega) Q sweep
  · exact record_at o B _ 1 (d-k) true (sweep_state o B rank hq hk ex U st) (by omega) (by omega) last

theorem slide_records {m d k} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    let cap := 2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))
    ∀ Q ∈ (slide o B k).calls, MoveRecord o B cap Q := by
  intro cap
  let t := (d+3)*(2*d+1)
  have trace (f : ℕ) (U : Change d) (b : ℕ) (st : C5.SlideState B U b) (room : b+f*t ≤ cap) :
      ∀ Q ∈ (slideLoop o B k f U).calls, MoveRecord o B cap Q := by
    induction f generalizing U b with
    | zero => simp [slideLoop,paid]
    | succ f ih =>
      rw [Nat.succ_mul] at room
      intro Q hit
      simp only [slideLoop,SlideHistory.bind_calls] at hit
      rcases List.mem_append.mp hit with now|later
      · exact tour_records o B rank hq hk ex U st (by change b+t ≤ cap; omega) Q now
      · split at later
        · exact ih _ (b+t) (tour_state o B rank hq hk ex U st) (by omega) Q later
        · exact False.elim (List.not_mem_nil later)
  have start : C5.SlideState B 1 (2*width B) :=
    ⟨by simp,by rw [C5.ArithmeticProof.initial_basis]; exact C5.input_columns B _ le_rfl⟩
  rw [slide,SlideHistory.bind_calls]
  exact trace (SlideInner.bitsOfVolume B k+1) 1 _ start le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
