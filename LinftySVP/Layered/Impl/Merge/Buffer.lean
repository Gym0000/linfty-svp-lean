import LinftySVP.Layered.Impl.Merge.Difference
import LinftySVP.Layered.Impl.Merge.Bank
import LinftySVP.Layered.Impl.Merge.MeasuredWidth
import LinftySVP.Layered.Impl.Merge.Schedule

/-! The retained array is in encounter order. The model carries the reverse
accumulator. These equations join the typed coordinates with all flat words
read by the final packet copier. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Buffer
open Algorithm Structured Kit Model
open scoped Classical

def words {n} (acc : List (Vec n)) := acc.reverse.flatMap wordsV
def width (A : Instance) := ((A.xs++A.ys).flatMap wordsV).toFinset.sup bits

theorem vec_len {n} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
theorem length {n} (acc : List (Vec n)) : (words acc).length = acc.length*(2*n) := by
  simp [words,List.length_flatMap,vec_len]
theorem cons {n} (x : Vec n) (acc : List (Vec n)) : words (x::acc) = words acc ++ wordsV x := by
  simp [words]

theorem entry_bits (A : Instance) (x : Vec A.n) (mem : x ∈ A.xs++A.ys) (i : Fin A.n) :
    Coordinates.Width (x i) (width A) := by
  have part {z : ℤ} (h : z ∈ wordsQ (x i)) : bits z ≤ width A :=
    Finset.le_sup (f := bits) (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨x,mem,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩⟩))
  exact ⟨part (z := (x i).num) (by simp [wordsQ]),part (z := ((x i).den:ℤ)) (by simp [wordsQ])⟩

private theorem sup_le {A : Instance} {B} (bound : ∀ x ∈ A.xs++A.ys, ∀ i, Coordinates.Width (x i) B) : width A ≤ B := by
  apply Finset.sup_le; intro z hz
  obtain ⟨v,hv,row⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  obtain ⟨vs,hvs,hz⟩ := List.mem_flatten.mp row
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hvs
  change z ∈ [(v i).num,(↑(v i).den:ℤ)] at hz
  rcases List.mem_cons.mp hz with rfl|tail
  · exact (bound v hv i).num
  · obtain rfl := List.mem_singleton.mp tail; exact (bound v hv i).den

theorem encoded_bound (A : Instance) {red} (call : A.callable red) : width A ≤ WireFacts.B A.a :=
  sup_le (WireFacts.payload_width call.2).2

theorem price_bound (A : Instance) {red} (spec : ReductionSpec red) (call : A.callable red) :
    (33+24*width A)*A.n+9 ≤ 10^30*A.a.X^95 := by
  have le : width A ≤ MeasuredWidth.amount A.a := sup_le (MeasuredWidth.reachable spec call.1)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)) _).trans
    (MeasuredWidth.append_price A.a)

theorem of_row {n m p} (x : Vec n) (row : Key.Row m p x) : Frame.Stored m p (wordsV x) := by
  induction n generalizing p with
  | zero => intro i hi; rw [vec_len] at hi; omega
  | succ n ih =>
    have first : Key.Cell m p (x 0) := by simpa using row 0
    have tail : Key.Row m (p+2) (Fin.tail x) := by
      intro i
      have c := row i.succ
      change Key.Cell m (p+2+2*i.val) (x i.succ)
      rwa [show p+2+2*i.val = p+2*i.succ.val by simp; omega]
    have eq : wordsV x = [((x 0).num),((x 0).den:ℤ)] ++ wordsV (Fin.tail x) := by
      simp [wordsV,wordsQ,List.ofFn_succ,Fin.tail]
    rw [eq]; intro i hi
    cases i with
    | zero => simpa using first.num
    | succ i =>
      cases i with
      | zero => exact first.den
      | succ i =>
        have valid : i < (wordsV (Fin.tail x)).length := by simpa using hi
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (ih (Fin.tail x) tail) i valid

theorem append_words {m p xs ys} (a : Frame.Stored m p xs) (b : Frame.Stored m (p+xs.length) ys) :
    Frame.Stored m p (xs++ys) := by
  intro i hi
  by_cases left : i < xs.length
  · rw [List.getElem_append_left left]; exact a i left
  · have bound : i-xs.length < ys.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega)]
    convert b (i-xs.length) bound using 2 <;> omega

structure Stored (A : Instance) (acc : List (Vec A.n)) (m : Memory) : Prop where
  cap : acc.length ≤ Lcap A.n
  memory : Frame.Stored m A.output (words acc)
  bounded : ∀ z ∈ words acc, bits z ≤ (A.w.env 0).width

theorem empty (A : Instance) (m : Memory) : Stored A [] m :=
  ⟨Nat.zero_le _,fun i hi => by simp [words] at hi,by simp [words]⟩

theorem preserve {A : Instance} {acc m v} (h : Stored A acc m)
    (keep : ∀ i, A.output ≤ i → i < A.output+acc.length*(2*A.n) → v i = m i) : Stored A acc v := by
  refine ⟨h.cap,?_,h.bounded⟩
  intro i hi
  exact (keep _ (by omega) (by rw [length] at hi; omega)).trans (h.memory i hi)

theorem append {A : Instance} {acc : List (Vec A.n)} {m v : Memory} {x y : Vec A.n} (h : Stored A acc m)
    (lt : acc.length < Lcap A.n) (row : Key.Row v (A.output+acc.length*(2*A.n)) (x-y))
    (keep : ∀ i, A.output ≤ i → i < A.output+acc.length*(2*A.n) → v i = m i)
    (bound : ∀ i, Coordinates.Width ((x-y) i) ((A.w.env 0).width)) : Stored A ((x-y)::acc) v := by
  refine ⟨lt,?_,?_⟩ <;> rw [cons]
  · apply append_words (preserve h keep).memory
    rw [length]; exact of_row _ row
  · intro z hz
    rcases List.mem_append.mp hz with old|fresh
    · exact h.bounded _ old
    · obtain ⟨v,hv,mem⟩ := List.mem_flatten.mp fresh
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      change z ∈ [((x-y) i).num,(((x-y) i).den:ℤ)] at mem
      rcases List.mem_cons.mp mem with rfl|last
      · exact (bound i).num
      · obtain rfl := List.mem_singleton.mp last; exact (bound i).den

theorem difference_width {B : ℕ} {x y : ℚ} (X : Coordinates.Width x B) (Y : Coordinates.Width y B) :
    Coordinates.Width (x-y) (2*B+1) := by
  obtain ⟨num,_,den⟩ := Coordinates.bounds x y X Y
  obtain ⟨n,d⟩ := Difference.canonical x y
  exact ⟨n.symm ▸ (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans num,
    d.symm ▸ (Nat.size_le_size (Nat.div_le_self ..)).trans (den.trans (Nat.le_succ _))⟩

theorem left_rows (A : Instance) {m} (p : PacketData A.w A.req.payload m)
    (pre xs : List (Vec A.n)) (e : A.xs = pre++xs) : Seek.LeftRows m (A.left+2*A.n*pre.length) xs := by
  intro i
  have lt : pre.length+i.val < A.xs.length := by rw [e,List.length_append]; omega
  have val : A.xs[pre.length+i.val] = xs[i.val] := by
    simp only [e,List.getElem_append_right (show pre.length ≤ pre.length+i.val by omega),Nat.add_sub_cancel_left]
  have given := (Key.packet_rows p).1 ⟨pre.length+i.val,lt⟩
  change Key.Row m (A.left+2*A.n*(pre.length+i.val)) A.xs[pre.length+i.val] at given
  simpa only [val,Nat.mul_add,Nat.add_assoc] using given

end LinftySVP.Layered.Main.Impl.Merge.Buffer
