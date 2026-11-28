import LinftySVP.Layered.Enumeration.Impl.Collect.Parent

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

set_option linter.unusedSimpArgs false

def receiveWrites : Finset ℕ := {3,4,110,118,257}

theorem coordinateReply_tag (a : Input) (x : Vec a.n) :
    (coordinateReply a x)[0]? = some (if x ∈ lattice a.B ∧ x ≠ 0 then 0 else -1) := by
  by_cases h : x ∈ lattice a.B ∧ x ≠ 0 <;> simp [coordinateReply,h]

theorem receiveCoordinates_path {p : Prices} {a : Input} {w : Window} {parent : List ℤ} {m : Memory}
    (x : Vec a.n) (hi : w.hi ≤ (rootWindow a).hi) (room : payloadEnd w parent + 3 ≤ w.hi)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi) (head : m w.ptr = parent.length)
    (parentWords : Stored m (w.ptr+1) parent)
    (tag : m (payloadEnd w parent+2) = (if x ∈ lattice a.B ∧ x ≠ 0 then 0 else -1)) :
    ∃ u, Steps (p.window a) receiveCoordinates m u 10 ∧ SameOutside receiveWrites m u ∧
      PacketData w parent u ∧ u 118 = (payloadEnd w parent+3 : ℕ) ∧
      u 3 = (if x ∈ lattice a.B ∧ x ≠ 0 then 1 else 0) := by
  let b := payloadEnd w parent
  let tagVal : ℤ := if x ∈ lattice a.B ∧ x ≠ 0 then 0 else -1
  have high := globalHi p a hi; have above := w.above
  have be : b = w.ptr+parent.length+1 := rfl; have th : m (b+2) = tagVal := tag
  have p4 : w.ptr ≠ 4 := by omega
  have p4' : 4 ≠ w.ptr := by omega
  have hnb (r : ℕ) (hr : r ≤ 257) : b+2 ≠ r := by omega
  have add : (w.ptr : ℤ)+parent.length+1 = b := by push_cast; omega
  have tagAt : ((b : ℤ)+1+1).toNat = b+2 := by omega
  have tagAt' : ((b : ℤ)+2).toNat = b+2 := by omega
  have wTag : bits tagVal ≤ ((p.window a).env 0).width := by
    unfold tagVal; split; exact Nat.zero_le _; exact addressWord _ (n := 1) (by omega)
  have safe : safeBlock (p.window a) receiveOps m := by
    collect_eval [receiveOps,base,brk,head,th,p4,hnb,Nat.reduceLeDiff,add,tagAt,tagAt',wTag]
  have wr : writesIn receiveWrites receiveOps m := by
    collect_eval [receiveWrites,receiveOps,base,brk,head,th,add,tagAt,tagAt']
  let u := evalBlock receiveOps m; have f := evalBlock_frame wr
  refine ⟨u,Steps.block _ safe,f,
    ⟨(f 0 (by decide)).trans base,(f 1 (by decide)).trans brk,(f 2 (by decide)).trans top,
      by collect_eval [u,receiveOps,base,brk,head,th,add,tagAt,tagAt',p4'],by omega,
      (f _ (by simp [receiveWrites]; omega)).trans head,
      stored_stable parentWords f (by intro i _; simp [receiveWrites]; omega)⟩,
    by collect_eval [u,receiveOps,base,brk,head,th,add,tagAt,tagAt',p4'], ?_⟩
  collect_eval [u,receiveOps,base,brk,head,th,add,tagAt,tagAt',p4']
  by_cases ok : x ∈ lattice a.B ∧ x ≠ 0 <;> simp [tagVal,ok,p4,p4',head,brk,add,tagAt,tagAt',th,hnb,Nat.reduceLeDiff] <;> omega

end LinftySVP.Layered.Enumeration.Impl.Collect
