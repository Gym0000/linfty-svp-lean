import LinftySVP.Layered.Impl.Terminal.Resources
import LinftySVP.Layered.Impl.AdaptersReadback

/-! Translate the two frozen original list slices into the rational operands
of the report loop using the selected occurrence IDs. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit Moments ReduceBasis
open private Adapters.stored_chunk from LinftySVP.Layered.Impl.AdaptersReadback

def rowAddr (p n i : ℕ) := p+1+i*(2*n)

private theorem vectorAt_of_words {m : Memory} {p n : ℕ} (x : Vec n)
    (stored : Packet.Stored m p (wordsV x)) : Difference.VectorAt m p x := by
  intro i
  have pair := Adapters.stored_chunk (k := 2) (fun j => wordsQ (x j)) (fun _ => rfl) stored i
  refine ⟨?_,?_⟩
  · simpa [Difference.atRow,Nat.mul_comm,wordsQ] using pair 0 (by simp [wordsQ])
  · simpa [Difference.atRow,Nat.mul_comm,wordsQ] using pair 1 (by simp [wordsQ])

private theorem fromList {m : Memory} {p n : ℕ} (xs : List (Vec n))
    (stored : Packet.Stored m p (listWords xs)) (i : (OccurrenceList.ofList xs).ID) :
    Difference.VectorAt m (rowAddr p n i.val) ((OccurrenceList.ofList xs).value i) := by
  let data : Packet.Stored m (p+1) (xs.flatMap wordsV) := Packet.right (xs := [(xs.length : ℤ)]) stored
  have packed : (List.ofFn fun t : Fin xs.length => wordsV xs[t.val]).flatten = xs.flatMap wordsV := by
    rw [List.ofFn_getElem_eq_map, List.flatMap_def]
  apply vectorAt_of_words
  exact Adapters.stored_chunk (k := 2*n) (fun t : Fin xs.length => wordsV xs[t.val])
    (fun _ => vector_length _) (packed.symm ▸ data) i

theorem original_rows {a : Input} {d : GridData a.n} {z xs ys b w m}
    (input : Packet.Stored m w.ptr (((Request.terminal (a := a) d z xs ys b).payload.length : ℤ) ::
      (Request.terminal (a := a) d z xs ys b).payload))
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) :
    Difference.VectorAt m (rowAddr (Packet.leftPtr w a.n) a.n i.val) ((OccurrenceList.ofList xs).value i) ∧
    Difference.VectorAt m (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) ((OccurrenceList.ofList ys).value j) := by
  let pre := front (a := a) d z
  let req := Request.terminal (a := a) d z xs ys b
  have content : Packet.Stored m (w.ptr+1) (((pre++listWords xs)++listWords ys)++wordsV b.val) :=
    Packet.right (xs := [(req.payload.length : ℤ)]) input
  have l := Packet.right (Packet.left (Packet.left content))
  have r := Packet.right (Packet.left content)
  have lp : w.ptr+1+pre.length = Packet.leftPtr w a.n := by rw [front_length]; rfl
  have rp : w.ptr+1+(pre++listWords xs).length = Packet.rightPtr w a.n xs.length := by
    rw [List.length_append,← Nat.add_assoc,lp,listWords_length]; rfl
  rw [lp] at l
  rw [rp] at r
  exact ⟨fromList xs l i,fromList ys r j⟩

theorem original_difference {red : Reduction} (spec : ReductionSpec red) {a : Input}
    {d : GridData a.n} {z xs ys b w m} (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
    (atRoot : TerminalAt red a d z xs ys)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (input : Packet.Stored m w.ptr (((Request.terminal (a := a) d z xs ys b).payload.length : ℤ) ::
      (Request.terminal (a := a) d z xs ys b).payload)) {dst : ℕ}
    (scratch : Packet.bestPtr w a.n xs.length ys.length ≤ dst) (cap : dst+2*a.n ≤ w.hi)
    (cur : Difference.Cursor m (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst a.n) :
    ∃ u k, Steps w Difference.code m u k ∧ k ≤ (84+60*rowBits a d)*a.n+3 ∧
      SameOutside (Difference.writes dst a.n) m u ∧
      Packet.Stored u dst (wordsV ((OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j)) := by
  obtain ⟨⟨ell,he,root⟩,hx,hy⟩ := atRoot
  have node := NodeAt.root he root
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
    cur lhs rhs (row_width spec node xs hx (List.get_mem ..)) (row_width spec node ys hy (List.get_mem ..))
    (row_machine_width spec node size)
  exact ⟨u,k,run,cost,same,Difference.words_of_vector words⟩

end LinftySVP.Layered.Main.Impl.Terminal
