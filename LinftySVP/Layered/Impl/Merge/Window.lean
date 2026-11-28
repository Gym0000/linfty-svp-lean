import LinftySVP.Layered.Impl.Merge.Begin

/-! The live C8 arena. Input rows end at the original break. The table and
retained rows fit between the end of the 31-word spill and the backlink. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge
open Algorithm Model Kit Search Moments

structure Instance where
  a : Input
  w : Window
  d : GridData a.n
  level : ℕ
  xs : List (Vec a.n)
  ys : List (Vec a.n)

namespace Instance
variable (A : Instance)
abbrev n := A.a.n
def req := Request.merge (a := A.a) A.d A.level A.xs A.ys
def b := Frame.start A.req A.w
def C := 3^A.n
def base := A.b+31
def offsets := A.base+(A.n+1)*A.C
def ids := A.offsets+A.C
def output := A.ids+A.ys.length
def left := Empty.leftAddr A.w A.n+1
def right := Empty.rightAddr A.w A.n A.xs.length+1
def child := childWindow A.req A.w 1
def Y := OccurrenceList.ofList A.ys
def R := WireFacts.radius A.a A.d.ell (A.level+1)
def r := WireFacts.radius A.a A.d.ell A.level
def arena : Lookup.Arena := ⟨A.C,A.offsets,A.ids,A.right,2*A.n,A.ys.length⟩
def tree := InternalWork.occurrenceTable A.Y (ternary A.R.value)
def table (m : Memory) := Lookup.Stored A.arena m A.tree A.base 0
def idsFor (x : Vec A.n) := InternalWork.queryIds A.Y (ternary A.R.value) x
def size := sized A.w A.a 5 A.req.payload
def callable (r : Reduction) := MergeAt r A.a A.d A.level A.xs A.ys ∧ A.req.widthOK

theorem addresses (B : ℕ) (fit : A.ys.length ≤ Lcap A.n) (len : B ≤ Lcap A.n) :
    A.output+2*A.n*B < A.child.ptr := by
  have available := workspace_room A.a fit len
  change A.b+31+(A.n+1)*A.C+A.C+A.ys.length+2*A.n*B < A.b+1*page A.n A.a.S
  dsimp only [C,n]; omega

theorem child_fit (sz : A.size) : A.child.hi = A.w.hi ∧ A.child.width = A.w.width ∧
    A.child.ptr+4 ≤ A.w.hi := by
  have full := sz.1
  change A.b+5*page A.n A.a.S ≤ A.w.hi at full
  have pg : 1 ≤ page A.n A.a.S := by change 0 < page _ _; unfold page pageFactor; positivity
  simp only [child,childWindow,Window.atOffset,Nat.one_mul,true_and]
  change A.b+page A.n A.a.S+4 ≤ A.w.hi
  omega

theorem split (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) :
    257 < A.w.ptr ∧ A.w.ptr ≤ A.left ∧ A.left+2*A.n*A.xs.length ≤ A.right ∧
    A.right+2*A.n*A.ys.length = A.b ∧ A.b+31 ≤ A.child.ptr-1 ∧ A.arena.Fits A.w ∧
    A.base+(A.n+1)*A.C ≤ A.w.hi := by
  have hi := A.w.above
  have endRows : A.right+2*A.n*A.ys.length = A.b := data_end
  have space : A.output < A.child.ptr := by simpa only [Nat.mul_zero,Nat.add_zero] using A.addresses 0 fit (Nat.zero_le _)
  have bound := (A.child_fit sz).2.2
  have capPos : 0 < A.C := by dsimp [C]; positivity
  have mid : A.offsets = A.b+31+(A.n+1)*A.C := rfl
  have gapC := Nat.le_mul_of_pos_left A.C (Nat.succ_pos A.n)
  have id : A.ids = A.offsets+A.C := rfl
  have front : A.output = A.ids+A.ys.length := rfl
  have l1 : A.w.ptr ≤ A.left := by unfold left Empty.leftAddr; omega
  have l2 : A.left+2*A.n*A.xs.length ≤ A.right := by
    unfold left right Empty.rightAddr; rw [Nat.mul_comm A.n 2]; omega
  have stride : 2*A.n ≤ A.w.hi := by
    have := Nat.lt_two_pow_self (n := A.n)
    have pos : 2^A.n ≤ A.C := Nat.pow_le_pow_left (by decide) _
    have small : A.C+A.C ≤ A.ids := (Nat.add_le_add_right (gapC.trans (Nat.le_add_left _ (A.b+31))) A.C).trans_eq (by rw [id,mid])
    calc 2*A.n ≤ A.C+A.C := by omega
         _ ≤ A.ids := small
         _ ≤ A.output := Nat.le_add_right ..
         _ ≤ A.w.hi := space.le.trans (Nat.le_trans (Nat.le_add_right _ 4) bound)
  refine ⟨hi,l1,l2,endRows,by omega,?_,by change A.offsets ≤ _; omega⟩
  change 256 < A.offsets ∧ A.offsets+A.C ≤ _ ∧ 256 < A.ids ∧ A.ids+A.ys.length ≤ _ ∧ A.right+A.ys.length*(2*A.n) ≤ _ ∧ _
  rw [Nat.mul_comm A.ys.length (2*A.n)]
  exact ⟨by omega,by omega,by omega,by omega,by omega,stride⟩
where
  data_end := IndexFromPacket.data_end A.a A.w A.d A.level A.xs A.ys

theorem table_keep {m z : Memory} (stored : A.table m)
    (same : ∀ i, A.base ≤ i → i < A.output → z i = m i) : A.table z := by
  have lay {n : ℕ} (t : PackedQueryTree (Fin A.ys.length) 3 n) (ptr off : ℕ)
      (st : Lookup.Stored A.arena m t ptr off) (lo : A.base ≤ ptr) (cap : off+3^n ≤ A.C)
      (high : ptr+(n+1)*A.C ≤ A.offsets) : Lookup.Stored A.arena z t ptr off := by
    have hs : A.offsets ≤ A.ids := Nat.le_add_right ..
    have hb : A.base ≤ A.offsets := Nat.le_add_right ..
    have endId : A.output = A.ids+A.ys.length := rfl
    have eq : A.ids = A.offsets+A.C := rfl
    induction n generalizing ptr off with
    | zero =>
      obtain ⟨⟨head,count⟩,start,atStart,len,data⟩ := st
      have before : ptr+off < A.offsets := by simp at cap high; omega
      have openId : A.offsets+off < A.ids := by simp at cap; omega
      refine ⟨⟨(same _ (by omega) (by omega)).trans head,count⟩,
        start,(same _ (by change A.base ≤ A.offsets+off; omega) (by change A.offsets+off < A.output; omega)).trans atStart,len,?_⟩
      intro i; have il : i.val < t.length := i.isLt
      change start+t.length ≤ A.ys.length at len
      have ix : start+i.val < A.ys.length := (Nat.add_lt_add_left il start).trans_le len
      exact (same _ (by change A.base ≤ A.ids+_; omega) (by change A.ids+(start+i.val) < A.ids+A.ys.length; exact Nat.add_lt_add_left ix _)).trans (data i)
    | succ n ih =>
      obtain ⟨counts,children⟩ := t
      obtain ⟨top,down⟩ := st
      refine ⟨?_,?_⟩
      · intro u
        have fit := u.code.isLt
        have space : ptr+A.C ≤ A.offsets := (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos (n+1))) _).trans high
        exact ⟨(same _ (by omega) (by omega)).trans (top u).1,(top u).2⟩
      · intro i
        have b := Nat.mul_le_mul_right (3^n) (show i.val+1 ≤ 3 from i.isLt)
        rw [Nat.succ_mul] at b
        have pitch : 3^(n+1) = 3*3^n := by rw [pow_succ,mul_comm]
        apply ih _ _ _ (down i) (by change A.base ≤ ptr+A.C; omega) (by omega)
        change ptr+A.C+(n+1)*A.C ≤ _; rw [Nat.succ_mul (n+1)] at high; omega
  exact lay _ _ _ stored le_rfl (by simp [C]) le_rfl

end Instance
end LinftySVP.Layered.Main.Impl.Merge
