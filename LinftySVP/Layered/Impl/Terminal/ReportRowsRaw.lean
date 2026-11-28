import LinftySVP.Layered.Impl.Terminal.ReportEntry

/-! Execute an arbitrary pair subtraction using the actual widths of the
original input packet. Its total step bound is independent of geometry. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Moments ReduceBasis

theorem input_rows_width {a : Input} {d : GridData a.n} {z xs ys b}
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) :
    (∀ t, Rational.Width ((OccurrenceList.ofList xs).value i t) (payloadBits a)) ∧
    (∀ t, Rational.Width ((OccurrenceList.ofList ys).value j t) (payloadBits a)) := by
  have words {ls : List (Vec a.n)} (k : (OccurrenceList.ofList ls).ID) (x : ℤ) (hx : x ∈ wordsV ((OccurrenceList.ofList ls).value k)) :
      x ∈ listWords ls := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.get_mem ls k,hx⟩)
  have width {v : Vec a.n} (vw : ∀ x ∈ wordsV v, bits x ≤ payloadBits a) (t : Fin a.n) : Rational.Width (v t) (payloadBits a) := by
    have part {x : ℤ} (mem : x ∈ wordsQ (v t)) := vw x (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨t,rfl⟩,mem⟩)
    exact ⟨part (by simp [wordsQ]),part (by simp [wordsQ])⟩
  exact ⟨width (fun x h => wide x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (words i x h))))),
    width (fun x h => wide x (List.mem_append_left _ (List.mem_append_right _ (words j x h))))⟩

theorem arithmetic_room (a : Input) {w : Window} (hi : stdWidth a ≤ w.width) : 2*payloadBits a+1 ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have large := Nat.le_self_pow (by decide : (6:ℕ)≠0) X
  change 100*X^6 ≤ w.width at hi
  have small : payloadBits a+1 ≤ X := by dsimp [X]; omega
  simp only [Window.env]; omega

theorem difference_run {a : Input}
    {d : GridData a.n} {z xs ys b w m} (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (input : Packet.Stored m w.ptr (((Request.terminal (a := a) d z xs ys b).payload.length : ℤ) ::
      (Request.terminal (a := a) d z xs ys b).payload)) {dst : ℕ}
    (scratch : Packet.bestPtr w a.n xs.length ys.length ≤ dst) (cap : dst+2*a.n ≤ w.hi)
    (cur : Difference.Cursor m (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst a.n) :
    ∃ u k, Steps w Difference.code m u k ∧ k ≤ (84+60*payloadBits a)*a.n+3 ∧
      SameOutside (Difference.writes dst a.n) m u ∧
      Packet.Stored u dst (wordsV ((OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j)) := by
  obtain ⟨wx,wy⟩ := input_rows_width wide i j
  obtain ⟨lhs,rhs⟩ := original_rows input i j
  have leL := Nat.mul_le_mul_right (2*a.n) (Nat.succ_le_of_lt i.isLt)
  have leR := Nat.mul_le_mul_right (2*a.n) (Nat.succ_le_of_lt j.isLt)
  change (i.val+1)*(2*a.n) ≤ xs.length*(2*a.n) at leL
  change (j.val+1)*(2*a.n) ≤ ys.length*(2*a.n) at leR
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm xs.length,Nat.mul_comm ys.length] at leL leR
  have low := w.above
  have h1 : 257 < Packet.leftPtr w a.n := by unfold Packet.leftPtr; omega
  have h2 : 257 < Packet.rightPtr w a.n xs.length := by unfold Packet.rightPtr; omega
  unfold Packet.bestPtr at scratch
  have rend : Packet.rightPtr w a.n xs.length = Packet.leftPtr w a.n+(1+2*a.n*xs.length) := rfl
  have bounds : rowAddr (Packet.leftPtr w a.n) a.n i.val+2*a.n ≤ dst ∧
      rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val+2*a.n ≤ dst := by unfold rowAddr; omega
  obtain ⟨u,k,run,cost,same,words⟩ := Difference.vector_path _ _ (by unfold rowAddr; omega) bounds cap
    cur lhs rhs wx wy
    (arithmetic_room a size.2)
  exact ⟨u,k,run,cost,same,Difference.words_of_vector words⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
