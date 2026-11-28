import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Impl.AdaptersReadback

/-! Physical typed reduceBasis port. The writable matrix has the same extent
as the input. This interface exposes the individual canonical integer words
for computation and reconstructs the packet after an in-place execution. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.BasisPacket
open Algorithm Structured Model Kit

private def Stored (m : Memory) (p : ℕ) (xs : List ℤ) := ∀ i (hi : i<xs.length), m (p+i)=xs[i]

private theorem appended {m : Memory} (p : ℕ) (xs ys : List ℤ) :
    Stored m p (xs++ys) ↔ Stored m p xs ∧ Stored m (p+xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by simp; omega)).trans (List.getElem_append_left hi),?_⟩
    intro i hi
    have tail := (h (xs.length+i) (by simpa using hi)).trans (List.getElem_append_right (Nat.le_add_right ..))
    simpa [Nat.add_assoc] using tail
  · rintro ⟨a,b⟩ i hi
    by_cases left : i<xs.length
    · rw [List.getElem_append_left left]; exact a i left
    · rw [List.getElem_append_right (by omega)]
      have bound : i-xs.length<ys.length := by simp at hi; omega
      simpa only [show p+xs.length+(i-xs.length) = p+i by omega] using b (i-xs.length) bound

private theorem cons {m : Memory} (p : ℕ) (x : ℤ) (xs : List ℤ) :
    Stored m p (x::xs) ↔ m p=x ∧ Stored m (p+1) xs := by
  have single : Stored m p [x] ↔ m p=x := by
    constructor
    · intro h; simpa using h 0 (by simp)
    · intro h i hi; have : i=0 := by simpa using hi
      subst i; simpa using h
  simpa only [List.singleton_append,List.length_singleton,single] using (appended (m := m) p [x] xs)

private theorem chunks {m : Memory} {n k : ℕ} (f : Fin n → List ℤ)
    (len : ∀ i, (f i).length=k) (p : ℕ) :
    Stored m p (List.ofFn f).flatten ↔ ∀ i, Stored m (p+i.val*k) (f i) := by
  induction n generalizing p with
  | zero => simp [Stored]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,appended,len,ih (fun i => f i.succ) (fun i => len i.succ)]
    simp [Fin.forall_fin_succ,Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem pair {m : Memory} (p : ℕ) (x : ℚ) :
    Stored m p (wordsQ x) ↔ Rational.Pair m p x := by
  rw [wordsQ,cons,cons]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.num,h.den,(by simp [Stored])⟩⟩

private theorem vectorLength {n} (v : Vec n) : (wordsV v).length=2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

def length (n : ℕ) := 1+2*n*n

theorem payload_length {n} (A : RationalBasis n) : (wordsB A).length=length n := by
  simp [wordsB,length,List.length_flatten,List.map_ofFn,Function.comp_def,vectorLength,Nat.mul_comm,Nat.add_comm]

def Cells {n} (p : ℕ) (A : RationalBasis n) (m : Memory) :=
  ∀ i j, Rational.Pair m (p+2*(i.val*n+j.val)) (A i j)

private theorem payload {n} (w : Window) (A : RationalBasis n) (m : Memory) :
    Stored m (w.ptr+1) (wordsB A) ↔ m (w.ptr+1) = n ∧ Cells (w.ptr+2) A m := by
  rw [wordsB,cons,chunks (fun i => wordsV (A i)) (fun i => vectorLength (A i))]
  apply and_congr_right
  intro _
  have row (p : ℕ) (i : Fin n) : Stored m p (wordsV (A i)) ↔
      ∀ j, Rational.Pair m (p+j.val*2) (A i j) := by
    rw [wordsV,chunks (fun j => wordsQ (A i j)) (k := 2) (fun _ => rfl)]
    simp only [pair]
  simp only [row,Cells]
  have eq (i j : Fin n) : w.ptr+1+1+i.val*(2*n)+j.val*2 = w.ptr+2+2*(i.val*n+j.val) := by ring
  simp only [eq]

structure Header (w : Window) (n : ℕ) (m : Memory) : Prop where
  base : m 0=w.ptr
  brkReg : m 1=257
  top : m 2=w.hi
  brk : m 257=(w.ptr+length n+1 : ℕ)
  room : w.ptr+length n+1≤w.hi
  head : m w.ptr=length n
  dim : m (w.ptr+1)=n

theorem packetData_iff {w n m} (A : RationalBasis n) : PacketData w (wordsB A) m ↔
    Header w n m ∧ Cells (w.ptr+2) A m := by
  constructor
  · intro h
    obtain ⟨base,brk,cap,top,room,head,data⟩ := h
    obtain ⟨dim,raw⟩ := (payload w A m).mp data
    rw [payload_length] at top room head
    exact ⟨⟨base,brk,cap,top,room,head,dim⟩,raw⟩
  · rintro ⟨h,raw⟩
    refine ⟨h.base,h.brkReg,h.top,?_,?_,?_,(payload w A m).mpr ⟨h.dim,raw⟩⟩
    all_goals simpa only [payload_length] using (by first | exact h.brk | exact h.room | exact h.head)

theorem entry {w : Window} {a : Input} {m : Memory} (A : RationalBasis a.n) (pre : holds ((Request.reduceBasis A).input w) m) :
    Header w a.n m ∧ Cells (w.ptr+2) A m ∧ w.ptr+length a.n+1+2*page a.n a.S ≤ w.hi ∧
      stdWidth a ≤ w.width := by
  obtain ⟨d,sized,h⟩ := pre
  obtain ⟨head,raw⟩ := (packetData_iff A).mp (packetData (show holds (packet w (wordsB A)) m from ⟨d,h⟩))
  refine ⟨head,raw,?_,sized.2⟩
  simpa only [Request.levels,Request.payload,payload_length] using sized.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.BasisPacket
