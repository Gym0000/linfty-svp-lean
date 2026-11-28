import LinftySVP.Layered.Impl.Merge.GuardCall
import LinftySVP.Layered.Impl.Merge.Spill
import LinftySVP.Layered.Impl.Merge.Mixed

/-! C8's prepare code spills every persistent register at the original break
and writes the backlink, complete guard request and child break. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.PrepareGuard
open Algorithm Structured Kit Model
open Machine (Reg)
open private Spill.regRange from LinftySVP.Layered.Impl.Merge.Spill
set_option maxRecDepth 8192

def first : Ops := [.load 20 0,.add 20 20 0,.add 20 20 13]
def tail (list : Bool) : Ops :=
  [.sub 20 64 13,.store 20 0,.store 64 15,.add 20 64 13] ++
  (if list then [.store 20 13,.add 20 20 13,.store 20 63,.add 20 20 13,.store 20 43]
   else [.store 20 12,.add 20 20 13,.store 20 44,.add 20 20 13,.store 20 25]) ++
  [.add 20 20 13,.store 1 20,Machine.mov 7 64,.const 8 0]

def tailWrites (p : ℕ) := ({20,257,7,8,p-1,p,p+1,p+2,p+3}:Finset ℕ)
def writes (b p : ℕ) := insert 20 (cellRange b 31) ∪ tailWrites p

def xreg (mode : Bool) : Reg := if mode then 63 else 44
def yreg (mode : Bool) : Reg := if mode then 43 else 25
def tag (mode : Bool) : ℕ := if mode then 1 else 0

private theorem mark_run {w : Window} {m : Memory} (len : ℕ) (base : m 0 = w.ptr) (header : m w.ptr = len)
    (one : m 13 = 1) (fit : w.ptr+len+1 ≤ w.hi) :
    let u := evalBlock first m
    Steps w (block first) m u 3 ∧ SameOutside ({20}:Finset ℕ) m u ∧ u 20 = (w.ptr+len+1 : ℕ) := by
  let tr : List Words.Instruction := [.load 20 0 w.ptr len,.add 20 20 0 len w.ptr,.add 20 20 13 (len+w.ptr) 1]
  have above := w.above
  have ok : Words.valid w {20} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,
      Words.Instruction.value,Finsupp.update_apply,base,one,header]; omega
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change evalBlock first m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [e]; simp [tr,Words.replay,Words.Instruction.put,
    Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,Nat.add_comm]⟩

private def tailTrace (mode : Bool) (parent p x y : ℕ) : List Mixed.Line :=
  [.small (.sub 20 64 13 p 1),.small (.store 20 0 (p-1) parent),.small (.store 64 15 p 3),
   .small (.add 20 64 13 p 1),.small (.store 20 (if mode then 13 else 12) (p+1) (tag mode)),
   .small (.add 20 20 13 (p+1) 1),.word (.store 20 (xreg mode) (p+2) x),.small (.add 20 20 13 (p+2) 1),
   .word (.store 20 (yreg mode) (p+3) y),.small (.add 20 20 13 (p+3) 1),.small (.store 1 20 257 (p+4)),
   .small (.add 7 64 12 p 0),.small (.lit 8 0)]

structure ChildWords (w c : Window) (mode : Bool) (x y : ℕ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = c.hi
  pointer : m 7 = c.ptr
  zero : m 8 = 0
  link : m (c.ptr-1) = w.ptr
  len : m c.ptr = 3
  tag : m (c.ptr+1) = (PrepareGuard.tag mode : ℕ)
  xword : m (c.ptr+2) = x
  yword : m (c.ptr+3) = y
  endAddr : m 257 = (c.ptr+4 : ℕ)

theorem ChildWords.ready {w c mode x y m} (h : ChildWords w c mode x y m) (room : c.ptr+4 ≤ c.hi) :
    GuardCallPath.Ready w c mode x y m := by
  have high := c.above
  refine ⟨h.parent,h.pointer,h.zero,h.link,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simpa [Finsupp.update_apply] using h.brk
  · simpa [Finsupp.update_apply] using h.top
  · simpa [Finsupp.update_apply,GuardCallPath.request,Nat.add_assoc] using h.endAddr
  · simpa [GuardCallPath.request,Nat.add_assoc] using room
  · simpa [Finsupp.update_apply,GuardCallPath.request,show c.ptr ≠ 0 by omega] using h.len
  · intro i hi
    have lt : i < 3 := by simpa [GuardCallPath.request] using hi
    interval_cases i <;> cases mode <;> simp [GuardCallPath.request,tag,Finsupp.update_apply,h.tag,h.xword,h.yword,
      Nat.add_assoc] at * <;> rfl

set_option maxHeartbeats 1300000 in
private theorem stage_tail {w c : Window} (mode : Bool) (x y : ℕ) (m : Memory) (base : m 0 = w.ptr)
    (brk : m 1 = 257) (top : m 2 = c.hi) (child : m 64 = c.ptr) (zero : m 12 = 0)
    (one : m 13 = 1) (three : m 15 = 3) (X : m (xreg mode).val = x) (Y : m (yreg mode).val = y)
    (parent : w.ptr < c.ptr-1) (room : c.ptr+4 ≤ w.hi)
    (wx : x.size ≤ (w.env 0).width) (wy : y.size ≤ (w.env 0).width) :
    let u := evalBlock (tail mode) m
    Steps w (block (tail mode)) m u 13 ∧ SameOutside (tailWrites c.ptr) m u ∧ ChildWords w c mode x y u := by
  let p := c.ptr
  let tr := tailTrace mode w.ptr p x y
  have low := w.above
  have high : 257 < p-1 := by dsimp [p]; omega
  have Yw : addressBits y ≤ _ := wy
  have tagR : m (if mode then 13 else 12) = (tag mode : ℕ) := by cases mode <;> first | exact zero | exact one
  have fit : p+4 ≤ w.hi := room
  have sx : 13 < (xreg mode).val ∧ (xreg mode).val ≠ 20 ∧ (xreg mode).val < 256 := by cases mode <;> decide
  have sy : 13 < (yreg mode).val ∧ (yreg mode).val ≠ 20 ∧ (yreg mode).val < 256 := by cases mode <;> decide
  have cp : m 64 = (p:ℤ) := child
  have htag : tag mode ≤ 1 := by cases mode <;> decide
  have ok : Mixed.valid w (tailWrites p) tr m := by
    cases mode <;> simp [xreg,yreg,tag] at X Y <;>
    simp [tr,tailTrace,tailWrites,Mixed.valid,Mixed.Line.legal,Mixed.Line.put,
      Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Finsupp.update_apply,base,brk,cp,three,one,zero,
      tagR,X,Y,wx,Yw] <;>
      (repeat' apply And.intro) <;> first | rfl | assumption | omega | ((repeat' split) <;> first | rfl | omega | assumption | simp [tag])
  obtain ⟨safe,writes,eqn⟩ := Mixed.trace (by omega) ok
  have eqOps : tr.map Mixed.Line.op = tail mode := by cases mode <;> rfl
  rw [eqOps] at safe writes eqn
  have path := Steps.block _ safe
  have len : (tail mode).length=13 := by cases mode <;> rfl
  refine ⟨len ▸ path,evalBlock_frame writes,?_⟩
  constructor <;> rw [eqn] <;>
    simp [tr,tailTrace,Mixed.replay,Mixed.Line.put,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Finsupp.update_apply,base,brk,top,p]
    <;> (repeat' split) <;> first | assumption | omega | rfl

/-- Spill, stage the backlink and packet, and retain an exact copy of all
31 words through the end of prepare. -/
theorem steps {w c : Window} (mode : Bool) (x y len : ℕ) (m : Memory)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = c.hi) (header : m w.ptr = len)
    (child : m 64 = c.ptr) (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3)
    (X : m (xreg mode).val = x) (Y : m (yreg mode).val = y)
    (before : w.ptr+len+1+31 ≤ c.ptr-1) (hi : c.hi = w.hi) (room : c.ptr+4 ≤ c.hi)
    (wx : x.size ≤ (w.env 0).width) (wy : y.size ≤ (w.env 0).width)
    (stored : ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width) :
    let b := w.ptr+len+1
    ∃ z, Steps w (Machine.stage mode) m z 78 ∧ SameOutside (writes b c.ptr) m z ∧
      GuardCallPath.Ready w c mode x y z ∧ Frame.Stored z b (Machine.savedRegs.map fun r => m r.val) := by
  let b := w.ptr+len+1
  let u := evalBlock first m
  have above := w.above
  have bh : 257 < b := by dsimp [b]; omega
  have lt : b+31 ≤ c.ptr-1 := before
  obtain ⟨mark,f,addr⟩ := mark_run (w := w) len base header one (by omega)
  have reg (r : Reg) (mem : r ∈ Machine.savedRegs) : u r.val = m r.val :=
    f _ (by have rw := Spill.regRange r mem; simp; omega)
  let v := evalBlock Machine.save u
  obtain ⟨spill,fr,_,data⟩ := Spill.save_steps (w := w) (p := b) bh (by omega) addr ((f 13 (by decide)).trans one)
    (fun r hr => reg r hr ▸ stored r hr)
  have vals : Machine.savedRegs.map (fun r => u r.val) = Machine.savedRegs.map (fun r => m r.val) :=
    List.map_congr_left reg
  rw [vals] at data
  have saved : SameOutside (insert 20 (cellRange b 31)) m v :=
    (f.mono (by simp)).trans fr
  have persist (i : ℕ) (small : i < 256) (ne : i ≠ 20) := saved i (by
    simp only [Finset.mem_insert,cellRange,Finset.mem_Ico,not_or]; omega)
  obtain ⟨tailRun,tailF,out⟩ := stage_tail (w := w) (c := c) mode x y v
    ((persist 0 (by decide) (by decide)).trans base) ((persist 1 (by decide) (by decide)).trans brk)
    ((persist 2 (by decide) (by decide)).trans top) ((persist 64 (by decide) (by decide)).trans child)
    ((persist 12 (by decide) (by decide)).trans zero) ((persist 13 (by decide) (by decide)).trans one)
    ((persist 15 (by decide) (by decide)).trans three)
    ((persist _ (xreg mode).isLt (by cases mode <;> decide)).trans X)
    ((persist _ (yreg mode).isLt (by cases mode <;> decide)).trans Y) (by omega) (hi ▸ room) wx wy
  let z := evalBlock (tail mode) v
  have path := Sequence.blocks (first++Machine.save) (tail mode) (Sequence.blocks first Machine.save mark spill) tailRun
  have eqn : Machine.stage mode = block ((first++Machine.save)++tail mode) := by
    cases mode <;> simp [Machine.stage,first,tail,List.append_assoc]
  refine ⟨z,eqn.symm ▸ path,(saved.mono Finset.subset_union_left).trans (tailF.mono Finset.subset_union_right),
    out.ready room,?_⟩
  intro i hi'
  have n : i < 31 := by simpa only [List.length_map,show Machine.savedRegs.length = 31 by decide] using hi'
  exact (tailF _ (by simp only [tailWrites,Finset.mem_insert,Finset.mem_singleton,not_or]; omega)).trans (data i hi')

end LinftySVP.Layered.Main.Impl.Merge.PrepareGuard
