import LinftySVP.Layered.Impl.Terminal.End

/-! Stage the single current update request from the parent's contiguous
scratch packet. The C2 return is an untagged vector of signed rational words. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit

namespace Update

def header : Ops :=
  [.const 8 0,.const 13 1,.add 17 7 13,.add 21 17 18,.sub 22 7 13,
   .store 22 0,.store 7 18,.store 1 21]
def headerWrites (c : Window) : Finset ℕ := {8,13,17,21,22,257,c.ptr-1,c.ptr}

def reload : Ops :=
  [.const 13 1,.load 12 0,.add 12 12 0,.add 12 12 13,.store 1 12,.load 7 12,
   .add 12 12 13,.load 22 12,.add 12 12 13,.load 23 12,.const 8 0,
   .add 17 22 8,.add 18 23 8,.add 16 7 13]
def doneOps : Ops := [.const 8 0,.add 16 22 8,.add 18 23 8,.const 25 0,.const 3 1]
def reloadWrites : Finset ℕ := {7,8,12,13,16,17,18,22,23,257}

structure Staged (w c : Window) (xs : List ℤ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  child : m 7 = c.ptr
  zero : m 8 = 0
  link : m (c.ptr-1) = w.ptr
  data : PacketData c xs (m.update 0 c.ptr)

end Update

def prepareReportUpdate : Text := .seq (block Update.header) Leaf.Copy.code
def receiveReportUpdate : Text := .seq (block Update.reload) (.seq Leaf.Copy.code (block Update.doneOps))

namespace Update
open Merge

private def headerTrace (w c : Window) (n : ℕ) : List Words.Instruction :=
  [.lit 8 0,.lit 13 1,.add 17 7 13 c.ptr 1,.add 21 17 18 (c.ptr+1) n,.sub 22 7 13 c.ptr 1,
   .store 22 0 (c.ptr-1) w.ptr,.store 7 18 c.ptr n,.store 1 21 257 (c.ptr+1+n)]

private def reloadTrace (w c : Window) (len dst n : ℕ) : List Words.Instruction :=
  let p := w.ptr+len+1
  [.lit 13 1,.load 12 0 w.ptr len,.add 12 12 0 len w.ptr,.add 12 12 13 (w.ptr+len) 1,
   .store 1 12 257 p,.load 7 12 p c.ptr,.add 12 12 13 p 1,.load 22 12 (p+1) dst,
   .add 12 12 13 (p+1) 1,.load 23 12 (p+2) n,.lit 8 0,.add 17 22 8 dst 0,
   .add 18 23 8 n 0,.add 16 7 13 c.ptr 1]

local macro "update_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    headerWrites,reloadWrites, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private theorem stageHeader {w c : Window} {m : Memory} {n : ℕ} (base : m 0 = w.ptr)
    (br : m 1 = 257) (child : m 7 = c.ptr) (count : m 18 = (n : ℤ))
    (low : w.ptr < c.ptr-1) (room : c.ptr+1+n ≤ w.hi) :
    let u := evalBlock header m
    Steps w (block header) m u 8 ∧ SameOutside (headerWrites c) m u ∧
    u 8 = 0 ∧ u 17 = ((c.ptr+1 : ℕ) : ℤ) ∧ u (c.ptr-1) = w.ptr ∧
    u c.ptr = (n : ℤ) ∧ u 257 = ((c.ptr+1+n : ℕ) : ℤ) := by
  have high := w.above
  have ok : Words.valid w (headerWrites c) (headerTrace w c n) m := by unfold headerTrace; update_trace
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w header m at safe
  change writesIn (headerWrites c) header m at touch
  change evalBlock header m = Words.replay (headerTrace w c n) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_,?_,?_,?_⟩ <;>
    rw [eqn] <;> unfold headerTrace <;> update_trace

def prepareWrites (c : Window) (n : ℕ) := headerWrites c ∪ Leaf.Copy.writes (c.ptr+1) n

theorem prepare_path {w c : Window} {m : Memory} {src : ℕ} {xs : List ℤ}
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = w.hi) (child : m 7 = c.ptr)
    (source : m 16 = src) (count : m 18 = xs.length)
    (low : w.ptr < src) (gap : src+xs.length ≤ c.ptr-1) (atTop : c.hi = w.hi)
    (room : c.ptr+1+xs.length ≤ c.hi) (data : Packet.Stored m src xs)
    (width : ∀ v ∈ xs, bits v ≤ (w.env 0).width) :
    ∃ u, Steps w prepareReportUpdate m u (8*xs.length+12) ∧
      SameOutside (prepareWrites c xs.length) m u ∧ Staged w c xs u := by
  have high := w.above
  obtain ⟨setup,hf,zero,dest,back,head,brk⟩ := stageHeader base br child count (by omega) (by omega)
  let v := evalBlock header m
  have old (i : ℕ) (h : i ∉ headerWrites c) : v i = m i := hf i h
  have cur : Leaf.Copy.Cursor v src (c.ptr+1) xs.length :=
    ⟨(old _ (by simp [headerWrites]; omega)).trans source,dest,
     (old _ (by simp [headerWrites]; omega)).trans count⟩
  have payload : Leaf.Copy.Stored v src xs := fun i hi =>
    (old _ (by simp [headerWrites]; omega)).trans (data i hi)
  obtain ⟨u,copy,cf,words⟩ := Leaf.Copy.path (w := w) (by omega) (by omega) (by omega)
    (by omega) (Or.inr (by omega)) cur payload width
  have kept (i : ℕ) (hi : i ∉ Leaf.Copy.bankWrites) (before : i < c.ptr+1) : u i = v i :=
    cf i (Leaf.Copy.reg_outside hi before)
  have reg (i : ℕ) (small : i ≤ 7) : u i = m i :=
    (kept _ (by simp [Leaf.Copy.bankWrites]; omega) (by omega)).trans
      (old _ (by simp [headerWrites]; omega))
  have fresh (i : ℕ) (large : 256 < i) (below : i < c.ptr+1) : u i = v i :=
    kept _ (by simp [Leaf.Copy.bankWrites]; omega) below
  have tagData (i : ℕ) (ni : i ≠ 0) : (u.update 0 c.ptr) i = u i := by simp [Finsupp.update_apply,ni]
  have costs : 8+(8*xs.length+4) = 8*xs.length+12 := by omega
  refine ⟨u,costs ▸ setup.seq copy,(hf.mono Finset.subset_union_left).trans (cf.mono Finset.subset_union_right),
    ⟨(reg 0 (by decide)).trans base,(reg 7 (by decide)).trans child,
    (kept 8 (by decide) (by omega)).trans zero,(fresh _ (by omega) (by omega)).trans back,
    ⟨by simp,(tagData 1 (by decide)).trans ((reg 1 (by decide)).trans br),
    (tagData 2 (by decide)).trans ((reg 2 (by decide)).trans (top.trans (congrArg Nat.cast atTop.symm))),
    ?_,by omega,?_,fun i hi => (tagData _ (by omega)).trans (words i hi)⟩⟩⟩
  · rw [tagData 257 (by decide),fresh 257 (by decide) (by omega),brk]
    congr 1; omega
  · exact (tagData _ (by omega)).trans ((fresh _ (by omega) (by omega)).trans head)

theorem reload_path {w c : Window} {m : Memory} {len dst n : ℕ}
    (base : m 0 = w.ptr) (br : m 1 = 257) (head : m w.ptr = (len : ℤ))
    (child : m (w.ptr+len+1) = c.ptr) (inc : m (w.ptr+len+2) = (dst : ℤ))
    (words : m (w.ptr+len+3) = (n : ℤ)) (low : w.ptr+len+3 < dst)
    (gap : dst+n ≤ c.ptr-1) (room : c.ptr+1+n ≤ w.hi) :
    let v := evalBlock reload m
    Steps w (block reload) m v 14 ∧ SameOutside reloadWrites m v ∧
      Leaf.Copy.Cursor v (c.ptr+1) dst n ∧ v 22 = dst ∧ v 23 = n ∧ v 257 = (w.ptr+len+1 : ℕ) := by
  have high := w.above
  have flip : len+w.ptr = w.ptr+len := Nat.add_comm ..
  have ok : Words.valid w reloadWrites (reloadTrace w c len dst n) m := by unfold reloadTrace; update_trace
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w reload m at safe
  change writesIn reloadWrites reload m at touch
  change evalBlock reload m = Words.replay (reloadTrace w c len dst n) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_,?_,?_⟩ <;> rw [eqn]
  · constructor <;> unfold reloadTrace <;> update_trace
  all_goals unfold reloadTrace; update_trace

end Update
end LinftySVP.Layered.Main.Impl.Terminal
