import LinftySVP.Layered.Enumeration.Impl.Collect.Common

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)

set_option linter.unusedSimpArgs false

theorem evalBlock_append (xs ys : Ops) (m : Memory) :
    evalBlock (xs++ys) m = evalBlock ys (evalBlock xs m) :=
  Merge.Signed.eval_append xs ys m

theorem safeBlock_append {W : Window} {xs ys : Ops} {m : Memory}
    (left : safeBlock W xs m) (right : safeBlock W ys (evalBlock xs m)) :
    safeBlock W (xs++ys) m :=
  Merge.Signed.safe_append left right

theorem block_append_step {W : Window} {xs ys : Ops} {m : Memory}
    (left : safeBlock W xs m) (right : safeBlock W ys (evalBlock xs m)) :
    Steps W (block (xs++ys)) m (evalBlock ys (evalBlock xs m)) (xs.length+ys.length) := by
  simpa only [evalBlock_append,List.length_append] using Steps.block _ (safeBlock_append left right)

theorem steps_append_eq {W : Window} {ops xs ys : Ops} {m u : Memory}
    (eq : ops = xs ++ ys) (s1 : safeBlock W xs m) (s2 : safeBlock W ys u) (hu : evalBlock xs m = u) :
    Steps W (block ops) m (evalBlock ys u) (xs.length + ys.length) := by
  subst eq; subst hu; exact block_append_step s1 s2

theorem publish_path {W w : Window} {xs : List ℤ} {m : Memory}
    (hi : w.hi ≤ W.hi) (room : w.ptr+xs.length+1 ≤ w.hi)
    (base : m 0 = w.ptr) (brkReg : m 1 = 257) (top : m 2 = w.hi) (one : m 4 = 1)
    (len : m 21 = xs.length) (read : Stored m (w.ptr+1) xs) :
    safeBlock W publishPacket m ∧ SameOutside (footprint w) m (evalBlock publishPacket m) ∧
      PacketData w xs (evalBlock publishPacket m) := by
  have above := w.above
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ w.ptr := by omega
  have pIn : w.ptr ∈ footprint w := packetCell le_rfl (by omega)
  have safe : safeBlock W publishPacket m := by
    collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff]
  have frame : writesIn (footprint w) publishPacket m := by
    collect_eval [publishPacket,base,brkReg,hne,Nat.reduceLeDiff,pIn,footprint]
  refine ⟨safe,evalBlock_frame frame,⟨?_,?_,?_,?_,room,?_,?_⟩⟩
  · collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff]
  · collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff]
  · collect_eval [publishPacket,base,brkReg,one,len,top,hne,Nat.reduceLeDiff]
  · collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff]
  · collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff]
    all_goals split <;> omega
  · intro i il
    have h1 : w.ptr+1+i ≠ 257 := by omega
    have h2 : w.ptr+1+i ≠ 22 := by omega
    collect_eval [publishPacket,base,brkReg,one,len,hne,Nat.reduceLeDiff,read i il,(by omega),h1,h2]

end LinftySVP.Layered.Enumeration.Impl.Collect
