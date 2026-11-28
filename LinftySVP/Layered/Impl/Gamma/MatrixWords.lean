import LinftySVP.Layered.Impl.Gamma.InputSize

/-! Exact address views between the Gamma packet and its row-major words. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.MatrixWords
open Algorithm Structured Model Kit

def Stored (m : Memory) (ptr : ℕ) (xs : List ℤ) := ∀ i (hi : i < xs.length), m (ptr+i) = xs[i]

theorem appended {m : Memory} (ptr : ℕ) (xs ys : List ℤ) :
    Stored m ptr (xs++ys) ↔ Stored m ptr xs ∧ Stored m (ptr+xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by simp; omega)).trans (List.getElem_append_left hi),?_⟩
    intro i hi
    have out := (h (xs.length+i) (by simpa using hi)).trans
      (List.getElem_append_right (Nat.le_add_right ..))
    simpa [Nat.add_assoc] using out
  · rintro ⟨first,rest⟩ i hi
    by_cases left : i < xs.length
    · rw [List.getElem_append_left left]; exact first i left
    · rw [List.getElem_append_right (by omega)]
      have bound : i-xs.length < ys.length := by simp at hi; omega
      simpa only [show ptr+xs.length+(i-xs.length) = ptr+i by omega] using rest (i-xs.length) bound

theorem cons {m : Memory} (ptr : ℕ) (x : ℤ) (xs : List ℤ) :
    Stored m ptr (x::xs) ↔ m ptr = x ∧ Stored m (ptr+1) xs := by
  have single : Stored m ptr [x] ↔ m ptr = x := by
    constructor
    · intro h; simpa using h 0 (by simp)
    · intro h i hi
      have : i = 0 := by simpa using hi
      subst i
      simpa using h
  simpa only [List.singleton_append,List.length_singleton,single] using (appended (m := m) ptr [x] xs)

private theorem chunks {m : Memory} {n k : ℕ} (f : Fin n → List ℤ)
    (len : ∀ i, (f i).length = k) (ptr : ℕ) :
    Stored m ptr (List.ofFn f).flatten ↔ ∀ i, Stored m (ptr+i.val*k) (f i) := by
  induction n generalizing ptr with
  | zero => simp [Stored]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,appended,len,ih (fun i => f i.succ) (fun i => len i.succ)]
    simp [Fin.forall_fin_succ,Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem pair {m : Memory} (ptr : ℕ) (x : ℚ) :
    Stored m ptr (wordsQ x) ↔ m ptr = x.num ∧ m (ptr+1) = (x.den : ℤ) := by
  rw [wordsQ,cons,cons]
  simp [Stored]

private theorem vectorLength {n} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem length {n} (B : RationalBasis n) : (wordsB B).length = 1+2*n*n := by
  change (n::InputSize.fractionWords B : List ℤ).length = _
  simp only [List.length_cons,(InputSize.fraction_length B)]
  omega

def slot (ptr n i j : ℕ) := ptr+2*n*i+2*j

theorem stored {n : ℕ} {m : Memory} (ptr : ℕ) (B : RationalBasis n) :
    Stored m ptr (wordsB B) ↔ m ptr = (n : ℤ) ∧
      ∀ i j : Fin n, m (slot (ptr+1) n i.val j.val) = (B i j).num ∧
        m (slot (ptr+1) n i.val j.val+1) = ((B i j).den : ℤ) := by
  rw [wordsB,cons,chunks (fun i => wordsV (B i)) (fun i => vectorLength (B i))]
  have row (p : ℕ) (i : Fin n) : Stored m p (wordsV (B i)) ↔
      ∀ j, m (p+j.val*2) = (B i j).num ∧ m (p+j.val*2+1) = ((B i j).den : ℤ) := by
    rw [wordsV,chunks (fun j => wordsQ (B i j)) (k := 2) (fun _ => rfl)]
    simp only [pair]
  simp only [row]
  have addr (i j : Fin n) : ptr+1+i.val*(2*n)+j.val*2 = slot (ptr+1) n i.val j.val := by
    unfold slot
    ring
  simp only [addr]

theorem original {a : Input} {w : Window} {p : ℕ} {m : Memory}
    (packet : PacketData w (inputWords a.B p) m) : Stored m (w.ptr+1) (wordsB a.B) :=
  ((appended _ (wordsB a.B) [(p : ℤ)]).mp packet.word).1

theorem entryBits {n : ℕ} (B : RationalBasis n) (i j : Fin n) {z : ℤ}
    (hz : z ∈ wordsQ (B i j)) : bits z ≤ inputSize B := by
  have inRow : z ∈ wordsV (B i) :=
    List.mem_flatten.mpr ⟨wordsQ (B i j),List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩
  have inMatrix : z ∈ InputSize.fractionWords B :=
    List.mem_flatten.mpr ⟨wordsV (B i),List.mem_ofFn.mpr ⟨i,rfl⟩,inRow⟩
  have h := InputSize.operand_le inMatrix
  rw [InputSize.size_eq]
  omega

end LinftySVP.Layered.Main.Impl.Gamma.MatrixWords
