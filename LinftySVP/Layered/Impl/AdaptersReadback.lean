import LinftySVP.Layered.Impl.Kit

/-! Decoding a child result uses the addressed packet even after register zero
has been restored to its parent. This includes the typed vector and matrix ports. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Adapters
open Algorithm Structured Model

private def Stored (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (hi : i < xs.length), m (p+i) = xs[i]

private theorem stored_packet (w : Window) (m : Memory) : Stored m (w.ptr+1) (readPacket w m) := by
  intro i hi
  simp [readPacket]

private theorem stored_left {m p} (xs ys : List ℤ) (h : Stored m p (xs++ys)) : Stored m p xs := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem_append_left hi)

private theorem stored_right {m p} (xs ys : List ℤ) (h : Stored m p (xs++ys)) :
    Stored m (p+xs.length) ys := by
  intro i hi
  have atWord := (h (xs.length+i) (by simpa using hi)).trans
    (List.getElem_append_right (Nat.le_add_right xs.length i))
  simpa [Nat.add_assoc] using atWord

private theorem stored_chunk {m : Memory} {n k : ℕ} (f : Fin n → List ℤ)
    (sizes : ∀ i, (f i).length = k) {p : ℕ} (h : Stored m p (List.ofFn f).flatten) (i : Fin n) :
    Stored m (p+i.val*k) (f i) := by
  induction n generalizing p with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using stored_left _ _ h
    · have tail := stored_right _ _ h
      rw [sizes 0] at tail
      have row := ih (fun t => f t.succ) (fun t => sizes t.succ) tail j
      simpa [Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using row

private theorem vector_length {n} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

private theorem vector_word {n m p} (v : Vec n) (h : Stored m p (wordsV v)) (i : Fin n) :
    (m (p+2*i.val) : ℚ) / (m (p+2*i.val+1) : ℚ) = v i := by
  have entry := stored_chunk (k := 2) (fun j => wordsQ (v j)) (fun _ => rfl) h i
  have num : m (p+2*i.val) = (v i).num := by simpa [Nat.mul_comm,wordsQ] using entry 0 (by simp [wordsQ])
  have den : m (p+2*i.val+1) = ((v i).den : ℤ) := by simpa [Nat.mul_comm,wordsQ] using entry 1 (by simp [wordsQ])
  rw [num,den,Int.cast_natCast,Rat.num_div_den]

theorem readCandidate_of_packet (a : Input) (w : Window) (m : Memory) (v : Candidate a.B)
    (h : readPacket w m = wordsV v.val) : readCandidate w a m = v := by
  have data := stored_packet w m
  rw [h] at data
  have read : (fun i : Fin a.n => (m (w.ptr+1+2*i.val) : ℚ) / (m (w.ptr+2+2*i.val) : ℚ)) = v.val := by
    funext i
    rw [show w.ptr+2+2*i.val = w.ptr+1+2*i.val+1 by omega]
    exact vector_word v.val data i
  simp only [readCandidate,read,checked_candidate a.B a.valid v,Option.getD_some]

theorem readBasis_of_packet {n} (w : Window) (m : Memory) (A : RationalBasis n)
    (h : readPacket w m = wordsB A) : readBasis n w m = A := by
  have data := stored_packet w m
  rw [h] at data
  let rows := fun i : Fin n => wordsV (A i)
  have matrix := stored_right [(n : ℤ)] (List.ofFn rows).flatten data
  funext i j
  change (m (w.ptr+2+2*(i.val*n+j.val)) : ℚ) / (m (w.ptr+2+2*(i.val*n+j.val)+1) : ℚ) = _
  rw [show w.ptr+2+2*(i.val*n+j.val) = (w.ptr+1+[(n : ℤ)].length+i.val*(2*n))+2*j.val by
    simp only [List.length_singleton]; ring]
  exact vector_word (A i) (stored_chunk rows (fun t => vector_length (A t)) matrix i) j

/-- Every genuine child returns a packet whose decoder depends only on its
length and payload. The fixed seed and public input/output ports are top-level. -/
structure ReturnEncoding (w : Window) (q : Protocol) where
  words : q.Out → List ℤ
  post : ∀ y, q.post y = packet w (words y)
  decode : ∀ y m, readPacket w m = words y → q.decode m = y

private def wireEncoding {α} (a : Input) (w : Window) (levels : ℕ) (xs : List ℤ)
    (f : α → List ℤ) (law : Comp α) : ReturnEncoding w (wire a w levels xs f law) :=
  ⟨id,fun _ => rfl,fun _ _ => id⟩

private def candidateEncoding (a : Input) (w : Window) (P : HProp) (law : Comp (Candidate a.B)) :
    ReturnEncoding w (resultPort a w P law) :=
  ⟨fun v => wordsV v.val,fun _ => rfl,fun v m => readCandidate_of_packet a w m v⟩

private def basisEncoding {cutoff} (r : Reduction) (sm : SmallSolution cutoff) (a : Input)
    (w : Window) (A : RationalBasis a.n) : ReturnEncoding w (protocol r sm a w (.reduceBasis A)) :=
  ⟨wordsB,fun _ => rfl,fun M m => readBasis_of_packet w m M⟩

def returnEncoding {cutoff} (r : Reduction) (sm : SmallSolution cutoff) (a : Input) (w : Window)
    (site : Site) (q : Request a site.child) (mode : site.mode q) : ReturnEncoding w (protocol r sm a w q) := by
  cases site <;> cases q <;> first
    | exact False.elim mode
    | exact basisEncoding r sm a w _
    | exact wireEncoding ..
    | exact candidateEncoding ..

end LinftySVP.Layered.Main.Impl.Adapters
