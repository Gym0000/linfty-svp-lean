import LinftySVP.Layered.Impl.Grid.Inverse
import LinftySVP.Layered.Impl.Candidate

/-! The integer matrix products used twice after a successful grid draw. All
three arrays are in the caller's window and the destination can be placed
on either side of each input. The loop reads signed entries directly. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Products
open Algorithm Structured Model Kit
open scoped Matrix
set_option maxRecDepth 5000
open Candidate.IntegerPreimage
open private Candidate.IntegerPreimage.productWith Candidate.IntegerPreimage.rectangle_product
  Candidate.IntegerPreimage.rectanglePlan Candidate.IntegerPreimage.rectangular_room
  Candidate.IntegerPreimage.productWithCells Candidate.IntegerPreimage.ProductPlan.frame
  Candidate.IntegerPreimage.productCells Candidate.IntegerPreimage.productScratch
  Candidate.IntegerPreimage.rect_vector from LinftySVP.Layered.Impl.Candidate

def matrixAt {n} (m : Memory) (p : ℕ) (A : ZMat n) := ∀ i j, m (p+i.val*n+j.val) = A i j
def vectorAt {n} (m : Memory) (p : ℕ) (v : ZVec n) := ∀ i, m (p+i.val) = v i
def matrixWidth {n} (A : ZMat n) (T : ℕ) := ∀ i j, (A i j).natAbs ≤ 2^T
def vectorWidth {n} (v : ZVec n) (T : ℕ) := ∀ i, (v i).natAbs ≤ 2^T

structure Pointers (m : Memory) (n p q o : ℕ) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  dim : m 7 = n
  lhs : m 60 = p
  rhs : m 61 = q
  dst : m 62 = o

structure Room (w : Window) (n p q o : ℕ) (rightWords outWords : ℕ) : Prop where
  lhs : 257 ≤ p
  rhs : 257 ≤ q
  dst : 257 ≤ o
  lhsEnd : p+n*n ≤ w.hi
  rhsEnd : q+rightWords ≤ w.hi
  dstEnd : o+outWords ≤ w.hi
  lhsApart : p+n*n ≤ o ∨ o+outWords ≤ p
  rhsApart : q+rightWords ≤ o ∨ o+outWords ≤ q

def writes (o len : ℕ) := Finset.Ico 70 91 ∪ ({ctl} ∪ Finset.Ico o (o+len))

def mv (trans : Bool) : Text :=
  Candidate.IntegerPreimage.productWith 60 61 62 (if trans then 4 else 7) (if trans then 7 else 4) 4 4 7 4

private theorem product_writes {n c r s p q o} (trans : Bool) :
    Candidate.IntegerPreimage.productWithCells (Candidate.IntegerPreimage.rectanglePlan n c r s p q o trans) ⊆ writes o (r*s) := by
  intro i hi
  simp [Candidate.IntegerPreimage.productWithCells,Candidate.IntegerPreimage.rectanglePlan,Candidate.IntegerPreimage.ProductPlan.frame,Candidate.IntegerPreimage.productCells,Candidate.IntegerPreimage.productScratch,writes,show ctl=256 from rfl] at hi ⊢
  omega

theorem mv_run {w : Window} {m : Memory} {n p q o T : ℕ} (trans : Bool)
    (A : ZMat n) (x : ZVec n) (hn : 0 < n)
    (regs : Pointers m n p q o) (room : Room w n p q o n n)
    (mat : matrixAt m p A) (vec : vectorAt m q x) (wa : matrixWidth A T) (wx : vectorWidth x T)
    (fit : 2*T+n+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w (mv trans) m u k ∧ k ≤ n*(10*n+24)+15 ∧
      SameOutside (writes o n) m u ∧ vectorAt u o ((if trans then Aᵀ else A).mulVec x) := by
  have rn : n ≤ w.hi := (Nat.le_add_left n q).trans room.rhsEnd
  have layout := Candidate.IntegerPreimage.rectangular_room (w := w) (p := p) (q := q) (o := o) (c := 1) (r := n) (s := 1)
    trans hn le_rfl le_rfl (by omega) rn room.lhs room.rhs room.dst room.lhsEnd
    (by simpa using room.rhsEnd) (by simpa using room.dstEnd) (by simpa using room.lhsApart) (by simpa using room.rhsApart)
  have grow : n*2^(2*T) ≤ 2^(2*T+n) := by
    rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  obtain ⟨u,k,path,cost,fr,out⟩ := Candidate.IntegerPreimage.rectangle_product trans 60 61 62 4 7 4 (by decide)
    regs.lhs regs.rhs regs.dst regs.one regs.dim regs.one regs.one regs.zero regs.dim
    layout le_rfl le_rfl (by decide) A (fun i (_ : Fin 1) => x i)
    mat (Candidate.IntegerPreimage.rect_vector vec) wa (fun i _ => wx i) grow (by simpa using fit)
  have sub := product_writes (n := n) (c := 1) (r := n) (s := 1) (p := p) (q := q) (o := o) trans
  simp only [Nat.mul_one] at sub
  refine ⟨u,k,path,by simpa using cost,fr.mono sub,?_⟩
  intro i
  have e := out i (0:Fin 1) i.isLt (by decide)
  change u (o+i.val*1+0) = (if trans then Aᵀ else A).mulVec x i at e
  simpa only [Nat.mul_one,Nat.add_zero] using e

end LinftySVP.Layered.Main.Impl.Grid.Products
