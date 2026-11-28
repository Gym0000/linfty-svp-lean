import LinftySVP.Layered.Impl.ReduceBasis.Traversal
import LinftySVP.Layered.Proofs.C14.Enumeration

/-! One row of the common-denominator matrix. A quotient in register 62
supplies successive low digits while register 60 walks the physical row. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def digit (q b R : ℕ) : ℤ := (q % b : ℕ) - (R : ℤ)

def rowSum (b R : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: xs, q => x * digit q b R + rowSum b R xs (q / b)

def mass (xs : List ℤ) := (xs.map Int.natAbs).sum

def Cells (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ j (hj : j < xs.length), m (p+j) = xs[j]

theorem digit_abs (q R : ℕ) : (digit q (2*R+1) R).natAbs ≤ R := by
  have h := Nat.mod_lt q (show 0 < 2*R+1 by omega)
  change ((↑(q % (2*R+1)) : ℤ) - R).natAbs ≤ R
  omega

theorem rowSum_ofFn {n} (f : Fin n → ℤ) (b R q : ℕ) :
    rowSum b R (List.ofFn f) q =
      ∑ i, f i * digit (q / b ^ i.val) b R := by
  induction n generalizing q with
  | zero => simp [List.ofFn_zero,rowSum]
  | succ n ih =>
    rw [List.ofFn_succ, rowSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      Nat.div_div_eq_div_mul]

theorem rowSum_digits {n} (f : Fin n → ℤ) (c : C14.Code n) :
    rowSum (C14.radix n) (C14.radius n) (List.ofFn f) c.val = ∑ j, f j * C14.digits c j := by
  rw [rowSum_ofFn]
  rfl

theorem rowSum_abs (R q : ℕ) (xs : List ℤ) :
    (rowSum (2*R+1) R xs q).natAbs ≤ R * mass xs := by
  induction xs generalizing q with
  | nil => simp [rowSum,mass]
  | cons x xs ih =>
    have term := Nat.mul_le_mul_left x.natAbs (digit_abs q R)
    simpa only [rowSum, mass, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_comm R x.natAbs]
      using (Int.natAbs_add_le _ _).trans (Nat.add_le_add
        (show (x * digit q (2*R+1) R).natAbs ≤ x.natAbs*R by simpa [Int.natAbs_mul] using term)
        (ih (q/(2*R+1))))

namespace Row

def ops : Ops := [.load 67 60, .emod 68 62 63, .sub 68 68 64, .ediv 62 62 63,
  .mul 68 68 67, .add 65 65 68, .add 60 60 66, .sub 61 61 66]

def code : Text := .whilePos 61 (block ops)
def writes : Finset ℕ := {ctl,60,61,62,65,67,68}

structure StateAt (m : Memory) (p k q R : ℕ) (acc : ℤ) : Prop where
  ptr : m 60 = p
  left : m 61 = k
  quotient : m 62 = q
  base : m 63 = (2*R+1 : ℕ)
  radius : m 64 = R
  sum : m 65 = acc
  one : m 66 = 1

private theorem body {w : Window} {m : Memory} {p k q R K : ℕ} {x acc : ℤ}
    (st : StateAt m p (k+1) q R acc) (head : m p = x)
    (room : p < w.hi) (bankRoom : 256 < p) (countRoom : k+1 ≤ w.hi)
    (qr : q.size ≤ (w.env 0).width) (br : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (rx : 0 < R) (budget : acc.natAbs + R*x.natAbs ≤ K) :
    let u := evalBlock ops m
    Steps w (block ops) m u 8 ∧ SameOutside writes m u ∧
      StateAt (u.update ctl 1) (p+1) k (q/(2*R+1)) R (acc + x*digit q (2*R+1) R) := by
  have scaled := Nat.le_mul_of_pos_left x.natAbs rx
  have xw : bits x ≤ (w.env 0).width := (Nat.size_le_size (show x.natAbs ≤ K by omega)).trans kw
  have aw : bits acc ≤ (w.env 0).width := (Nat.size_le_size (show acc.natAbs ≤ K by omega)).trans kw
  have rwid : bits (R : ℤ) ≤ (w.env 0).width :=
    (Nat.size_le_size (show R ≤ 2*R+1 by omega)).trans br
  have dw : bits (digit q (2*R+1) R) ≤ (w.env 0).width :=
    (Nat.size_le_size (digit_abs q R)).trans rwid
  have prod := Nat.mul_le_mul_right x.natAbs (digit_abs q R)
  have pw : bits (digit q (2*R+1) R * x) ≤ (w.env 0).width := by
    change (digit q (2*R+1) R * x).natAbs.size ≤ _
    rw [Int.natAbs_mul]
    exact (Nat.size_le_size (prod.trans (by omega))).trans kw
  have modw : bits ((q : ℤ) % (↑(2*R+1 : ℕ) : ℤ)) ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.mod_lt q (by omega : 0 < 2*R+1)).le).trans br
  have qw : bits (q : ℤ) ≤ (w.env 0).width := qr
  have bw : bits (↑(2*R+1 : ℕ) : ℤ) ≤ (w.env 0).width := br
  have ow := addressWidth (w := w) (show 1 ≤ w.hi by omega)
  have ptrw : addressBits p ≤ (w.env 0).width := addressWidth room.le
  have cw := addressWidth (w := w) countRoom
  change bits ((q : ℤ) % (↑(2*R+1 : ℕ) : ℤ) - ↑R) ≤ _ at dw
  change bits ((((q : ℤ) % (↑(2*R+1 : ℕ) : ℤ)) - ↑R) * x) ≤ _ at pw
  obtain ⟨ptr,left,quot,base,radius,sum,one⟩ := st
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,ptr,left,quot,base,radius,sum,one,head]
    simp only [bits,addressBits,FasterSVP.RAM.bits,FasterSVP.RAM.bitsN,Int.natAbs_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at *
    omega
  have touched : writesIn writes ops m := by
    simp [writesIn,writes,ops,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_⟩
  constructor <;> simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl = 256 from rfl,
    ptr,left,quot,base,radius,sum,one,head,digit,Int.natCast_ediv,Int.natCast_emod,mul_comm]

/-- Eight arithmetic/load instructions and three control instructions per
entry, and three control instructions on exit. Only the enumerated row is
read indirectly. The accumulator bound also covers negative intermediates. -/
theorem run {w : Window} {m : Memory} (xs : List ℤ) (p q R K : ℕ) (acc : ℤ)
    (st : StateAt m p xs.length q R acc) (data : Cells m p xs)
    (lo : 256 < p) (hi : p+xs.length ≤ w.hi) (positive : 0 < R)
    (qw : q.size ≤ (w.env 0).width) (bw : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (budget : acc.natAbs + R*mass xs ≤ K) :
    ∃ u, Steps w code m u (11*xs.length+3) ∧ SameOutside writes m u ∧
      u 60 = (p+xs.length : ℕ) ∧ u 65 = acc + rowSum (2*R+1) R xs q := by
  induction xs generalizing m p q acc with
  | nil =>
    have off : ¬ 0 < m 61 := by rw [st.left]; decide
    have word : bits (m 61) ≤ (w.env 0).width := by rw [st.left]; exact Nat.zero_le _
    refine ⟨_,Steps.whileDone (r := (61 : Fin 256)) off (by change 256 < _; simpa using (by omega : 256 < w.hi)) word,
      (SameOutside.refl writes m).update (by decide) 1,?_,?_⟩
    · simpa [show ctl = 256 from rfl,Finsupp.update_apply] using st.ptr
    · simpa [show ctl = 256 from rfl,Finsupp.update_apply,rowSum] using st.sum
  | cons x xs ih =>
    have tailRoom : p+1+xs.length ≤ w.hi := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hi
    have head := data 0 (by simp)
    have hbud : acc.natAbs + R*x.natAbs + R*mass xs ≤ K := by
      simpa only [mass,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_assoc] using budget
    obtain ⟨first,same,next⟩ := body st (by simpa using head) (by omega) lo
      (by simp only [List.length_cons] at hi; omega) qw bw kw positive (by omega)
    let v := (evalBlock ops m).update ctl 1
    have keep : SameOutside writes m v := same.update (by decide) 1
    have rest : Cells v (p+1) xs := by
      intro j hj
      rw [keep _ (by (simp [writes,show ctl = 256 from rfl]; omega)),show p+1+j = p+(j+1) by omega]
      exact data (j+1) (by simpa using hj)
    have term : (x*digit q (2*R+1) R).natAbs ≤ R*x.natAbs := by
      rw [Int.natAbs_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (digit_abs q R)
    have small := (Int.natAbs_add_le acc _).trans (Nat.add_le_add_left term _)
    obtain ⟨u,path,frame,ptr,value⟩ := ih (p+1) (q/(2*R+1)) _ next rest (by omega) tailRoom
      ((Nat.size_le_size (Nat.div_le_self ..)).trans qw) (by omega)
    have on : 0 < m 61 := by rw [st.left]; simp
    have width : bits (m 61) ≤ (w.env 0).width := st.left ▸ addressWidth (by omega)
    refine ⟨u,?_,keep.trans frame,?_,?_⟩
    · have step := Steps.whileMore (r := (61 : Fin 256)) on (by change 256 < _; omega) width first path
      rw [show 11*(x::xs).length+3 = 1+8+2+(11*xs.length+3) by simp only [List.length_cons]; omega]
      exact step
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ptr
    · simpa [rowSum,add_assoc] using value

end Row
end LinftySVP.Layered.Main.Impl.ExactSmall
