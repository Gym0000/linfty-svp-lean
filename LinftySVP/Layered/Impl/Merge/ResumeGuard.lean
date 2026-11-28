import LinftySVP.Layered.Impl.Merge.GuardCall
import LinftySVP.Layered.Impl.Merge.Spill
import LinftySVP.Layered.Impl.Merge.Mixed

/-! Restore the original break and read the complete register spill from the
actual parked heap. The child tag is fetched only after the old child pointer
has been recovered. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ResumeGuard
open Algorithm Structured Kit Model
open Machine (Reg)
open private Spill.regRange from LinftySVP.Layered.Impl.Merge.Spill

def head : Ops := Machine.constants ++ [.load 20 0,.add 20 20 0,.add 20 20 13,.store 1 20]
def finish : Ops := [.add 20 64 13,.load 66 20,.sub 21 12 66,.const 3 0]
def fixed : Finset ℕ := {12,13,14,15,20,257}
def written := fixed ∪ (insert 20 (Machine.savedRegs.map Fin.val).toFinset) ∪ {3,20,21,66}

private theorem head_run {w : Window} (len : ℕ) (m : Memory) (base : m 0 = w.ptr) (br : m 1 = 257)
    (header : m w.ptr = len) (room : w.ptr+len+1 ≤ w.hi) :
    let z := evalBlock head m
    Steps w (block head) m z 8 ∧ SameOutside fixed m z ∧
      z 12 = 0 ∧ z 13 = 1 ∧ z 14 = 2 ∧ z 15 = 3 ∧ z 20 = (w.ptr+len+1 : ℕ) ∧ z 257 = (w.ptr+len+1 : ℕ) := by
  let tr : List Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .load 20 0 w.ptr len,.add 20 20 0 len w.ptr,.add 20 20 13 (len+w.ptr) 1,.store 1 20 257 (len+w.ptr+1)]
  have above := w.above
  have ok : Words.valid w fixed tr m := by
    simp (disch := omega) [tr,fixed,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.value,
      Words.Instruction.put,Finsupp.update_apply,base,br,header] <;>
      (repeat' apply And.intro) <;> first | omega | assumption | ((repeat' split) <;> omega)
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change evalBlock head m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [e]; simp [tr,Words.replay,Words.Instruction.value,Words.Instruction.dest,Words.Instruction.put,
    Finsupp.update_apply,Nat.add_comm]

private theorem end_run {w : Window} (child : ℕ) (tag : ℤ) (m : Memory) (ptr : m 64 = child) (one : m 13 = 1)
    (zero : m 12 = 0) (ret : m (child+1) = tag) (high : 257 < child) (room : child+1 < w.hi)
    (word : bits tag ≤ (w.env 0).width) :
    let z := evalBlock finish m
    Steps w (block finish) m z 4 ∧ SameOutside ({3,20,21,66}:Finset ℕ) m z ∧ z 20 = (child+1 : ℕ) ∧
      z 66 = tag ∧ z 21 = -tag ∧ z 3 = 0 := by
  let tr : List Mixed.Line := [.small (.add 20 64 13 child 1),.word (.load 66 20 (child+1) tag),
    .word (.sub 21 12 66 0 tag),.small (.lit 3 0)]
  have valid : Mixed.valid w {3,20,21,66} tr m := by
    simp (disch := omega) [tr,Mixed.valid,Mixed.Line.legal,Mixed.Line.put,Words.Instruction.legal,Words.Instruction.dest,
      Words.Instruction.value,Words.Instruction.put,Signed.Line.allowed,Signed.Line.dest,Signed.Line.put,Signed.Line.value,
      Finsupp.update_apply,ptr,one,zero,ret,word,show bits (0:ℤ)=0 from rfl] <;>
      (repeat' apply And.intro) <;> first | rfl | omega | ((repeat' split) <;> omega)
  obtain ⟨safe,fr,e⟩ := Mixed.trace (by omega) valid
  change evalBlock finish m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [e]; simp [tr,Mixed.replay,Mixed.Line.put,Signed.Line.put,
    Signed.Line.dest,Signed.Line.value,Refines.Arithmetic.eval,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply]⟩

structure Readback (w : Window) (old : Memory) (child b : ℕ) (tag : ℤ) (m : Memory) : Prop where
  regs : ∀ r ∈ Machine.savedRegs, r.val ≠ 66 → m r.val = old r.val
  base : m 0 = w.ptr
  br : m 1 = 257
  endAddr : m 257 = b
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3
  address : m 20 = (child+1 : ℕ)
  sign : m 21 = -tag
  status : m 66 = tag
  flag : m 3 = 0

theorem steps {w : Window} (len child : ℕ) (tag : ℤ) (m old : Memory)
    (base : m 0 = w.ptr) (br : m 1 = 257) (header : m w.ptr = len) (oldChild : old 64 = child)
    (parked : Frame.Stored m (w.ptr+len+1) (Machine.savedRegs.map fun r => old r.val))
    (ret : m (child+1) = tag) (room : child+1 < w.hi) (apart : w.ptr+len+1+31 ≤ child-1)
    (width : ∀ r ∈ Machine.savedRegs, bits (old r.val) ≤ (w.env 0).width) (tagWidth : bits tag ≤ (w.env 0).width) :
    let b := w.ptr+len+1
    let z := evalBlock Machine.resume m
    Steps w (block Machine.resume) m z 74 ∧ SameOutside written m z ∧ Readback w old child b tag z := by
  let b := w.ptr+len+1
  let u := evalBlock head m
  have above := w.above
  have hi : 257 < b := by dsimp [b]; omega
  have gap : b+31 ≤ child-1 := apart
  obtain ⟨start,frame,zero,one,two,three,addr,bre⟩ := head_run (w := w) len m base br header (by omega)
  have num : Machine.savedRegs.length = 31 := by decide
  have data (i : ℕ) (lt : i < Machine.savedRegs.length) :
      u (b+i) = old Machine.savedRegs[i].val := by
    rw [frame _ (by simp [fixed]; omega)]
    have p := parked i (by simpa only [List.length_map] using lt)
    rw [List.getElem_map] at p; exact p
  let v := evalBlock Machine.restore u
  obtain ⟨reload,fr,pointer,regs⟩ := Spill.restore_steps (w := w) (p := b) hi (by omega) addr one
    (fun i lt => by
      rw [data i (by omega)]; exact width _ (List.getElem_mem (by omega)))
  have original (r : Reg) (mem : r ∈ Machine.savedRegs) : v r.val = old r.val := by
    obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
    subst r
    exact (regs i lt).trans (data i lt)
  have small (r : ℕ) (lo : r < 20) : v r = u r := fr _ (by
    simp only [Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or,not_exists]
    exact ⟨by omega,fun x hx => by obtain ⟨mem,eq⟩ := hx; have := Spill.regRange x mem; omega⟩)
  have large (r : ℕ) (lo : 256 < r) : v r = u r := fr _ (by
    simp only [Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or,not_exists]
    exact ⟨by omega,fun x hx => by obtain ⟨_,eq⟩ := hx; have := x.isLt; omega⟩)
  have ret' := (large (child+1) (by omega)).trans ((frame _ (by simp [fixed]; omega)).trans ret)
  obtain ⟨tail,ft,ptr,tagged,sign,flag⟩ := end_run (w := w) child tag v
    ((original 64 (by decide)).trans oldChild) ((small 13 (by decide)).trans one) ((small 12 (by decide)).trans zero)
    ret' (by omega) room tagWidth
  let z := evalBlock finish v
  have eqn : Machine.resume = (head++Machine.restore)++finish := by simp [Machine.resume,head,finish,List.append_assoc]
  have trace := Sequence.blocks (head++Machine.restore) finish (Sequence.blocks head Machine.restore start reload) tail
  rw [eqn,Signed.eval_append,Signed.eval_append]
  refine ⟨trace,((frame.mono Finset.subset_union_left).trans (fr.mono Finset.subset_union_right)).mono
    Finset.subset_union_left |>.trans (ft.mono Finset.subset_union_right),?_,?_,?_,?_,?_,?_,?_,?_,ptr,sign,tagged,flag⟩
  · intro r hr ne
    have range := Spill.regRange r hr
    exact (ft _ (by simp; omega)).trans (original r hr)
  · exact (ft 0 (by decide)).trans ((small 0 (by decide)).trans ((frame 0 (by decide)).trans base))
  · exact (ft 1 (by decide)).trans ((small 1 (by decide)).trans ((frame 1 (by decide)).trans br))
  · exact (ft 257 (by decide)).trans ((large 257 (by decide)).trans bre)
  · exact (ft 12 (by decide)).trans ((small 12 (by decide)).trans zero)
  · exact (ft 13 (by decide)).trans ((small 13 (by decide)).trans one)
  · exact (ft 14 (by decide)).trans ((small 14 (by decide)).trans two)
  · exact (ft 15 (by decide)).trans ((small 15 (by decide)).trans three)

end LinftySVP.Layered.Main.Impl.Merge.ResumeGuard
