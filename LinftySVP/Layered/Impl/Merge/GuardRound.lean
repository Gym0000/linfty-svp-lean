import LinftySVP.Layered.Impl.Merge.PrepareGuard
import LinftySVP.Layered.Impl.Merge.ResumeGuard

/-! One contiguous parent-to-child-to-parent trace. The same returned packet
supplies the status and payload read by receive. Reusable index and retained
cells lie between the register spill and the child's backlink. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.GuardRound
open Algorithm Structured Kit Model
open Machine (Reg)

def prefixText (s : Image) (mode : Bool) : Text :=
  .seq (Machine.stage mode) (.seq (GuardCallPath.text s mode) (block Machine.resume))

def writes (c : Window) (b : ℕ) :=
  PrepareGuard.writes b c.ptr ∪ footprint c ∪ ResumeGuard.written

theorem parent_subset {w c : Window} (b : ℕ) (front : w.ptr ≤ b) (middle : b+31 ≤ c.ptr-1)
    (same : c.hi=w.hi) (room : c.ptr+4 ≤ c.hi) : writes c b ⊆ footprint w := by
  intro i hi
  rcases Finset.mem_union.mp hi with core|bank
  · rcases Finset.mem_union.mp core with prep|child
    · simp only [PrepareGuard.writes,PrepareGuard.tailWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        cellRange,Finset.mem_Ico] at prep
      simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega
    · simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at child ⊢; omega
  · exact Finset.mem_union_left _ ((by decide : ResumeGuard.written ⊆ Finset.range 258) bank)

theorem parked {c : Window} {m z : Memory} {b i : ℕ} (f : SameOutside (writes c b) m z)
    (high : 257 < i) (before : i < c.ptr-1) (apart : i < b ∨ b+31 ≤ i) : z i = m i := by
  apply f; intro mem
  rcases Finset.mem_union.mp mem with core|bank
  · rcases Finset.mem_union.mp core with prep|child
    · simp only [PrepareGuard.writes,PrepareGuard.tailWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        cellRange,Finset.mem_Ico] at prep; omega
    · simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at child; omega
  · have lt := Finset.mem_range.mp ((by decide : ResumeGuard.written ⊆ Finset.range 258) bank); omega

private theorem reply0 (mode : Bool) (x y : ℕ) :
    0 < (GuardCallPath.reply mode x y).length ∧ bits ((GuardCallPath.reply mode x y)[0]?.getD 0) ≤ 3 := by
  cases mode <;> simp only [GuardCallPath.reply,Bool.false_eq_true,ite_false,ite_true] <;> split <;> simp <;> decide

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    {w c : Window} (mode : Bool) (x y len : ℕ) (m : Memory)
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = c.hi) (header : m w.ptr = len)
    (child : m 64 = c.ptr) (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3)
    (X : m (PrepareGuard.xreg mode).val = x) (Y : m (PrepareGuard.yreg mode).val = y)
    (before : w.ptr+len+1+31 ≤ c.ptr-1) (hi : c.hi = w.hi) (width : c.width = w.width) (room : c.ptr+4 ≤ c.hi)
    (wx : x.size ≤ (w.env 0).width) (wy : y.size ≤ (w.env 0).width) (ten : 10 ≤ (w.env 0).width)
    (bounds : ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width) :
    let b := w.ptr+len+1
    let words := GuardCallPath.reply mode x y
    ∃ z k, Steps w (prefixText s mode) m z k ∧ k ≤ 189 ∧ SameOutside (writes c b) m z ∧
      ResumeGuard.Readback w m c.ptr b (words[0]?.getD 0) z ∧ z 2 = c.hi ∧
      Frame.Stored z (c.ptr+1) words := by
  let b := w.ptr+len+1
  let list := GuardCallPath.reply mode x y
  have low := w.above
  have bHigh : 257 < b := by dsimp [b]; omega
  have gap : b+31 ≤ c.ptr-1 := before
  obtain ⟨u,pre,pf,ready,values⟩ := PrepareGuard.steps mode x y len m base br top header child zero one three X Y
    before hi room wx wy bounds
  obtain ⟨v,j,call,jc,cf,reply⟩ := GuardCallPath.steps s ad guard w c mode x y u ready
    (by omega) hi width wx wy ten
  have keep (i : ℕ) (lo : 257 < i) (edge : i < c.ptr) : v i = u i := cf i (by
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or]; omega)
  have old := (keep w.ptr low (by omega)).trans ((pf w.ptr (by
    simp only [PrepareGuard.writes,PrepareGuard.tailWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      cellRange,Finset.mem_Ico,not_or]; omega)).trans header)
  have preserved : Frame.Stored v b (Machine.savedRegs.map fun r => m r.val) := by
    intro i hi; have limit : i < 31 := by simpa only [List.length_map,show Machine.savedRegs.length = 31 by decide] using hi
    exact (keep _ (by omega) (by omega)).trans (values i hi)
  have ptrHigh := c.above
  have clean {i : ℕ} (pos : 0 < i) : (v.update 0 c.ptr) i = v i := by simp [Finsupp.update_apply,Nat.ne_of_gt pos]
  have vBr := (clean (by decide : 0 < 1)).symm.trans reply.child.brkReg
  have vTop := (clean (by decide : 0 < 2)).symm.trans reply.child.top
  have data (i : ℕ) (lt : i < list.length) : v (c.ptr+1+i) = list[i] :=
    (clean (by omega)).symm.trans (reply.child.word i lt)
  have tagData := data 0 (reply0 mode x y).1
  have tag : v (c.ptr+1) = list[0]?.getD 0 := by
    have nz : 0 < list.length := (reply0 mode x y).1
    rw [List.getElem?_eq_getElem nz]; simpa only [Nat.add_zero,Option.getD_some] using tagData
  obtain ⟨back,bf,recovered⟩ := ResumeGuard.steps len c.ptr (list[0]?.getD 0) v m reply.parent vBr old child preserved
    tag (by omega) before bounds ((reply0 mode x y).2.trans (by omega))
  let z := evalBlock Machine.resume v
  have rest (i : ℕ) (hi : 256 < i) (outside : i ≠ 257) := bf i (by
    intro q; have h := Finset.mem_range.mp ((by decide : ResumeGuard.written ⊆ Finset.range 258) q); omega)
  exact ⟨_,_,pre.seq (call.seq back),by change 78+(j+74) ≤ _; change j ≤ 1+24+12 at jc; omega,
    ((pf.mono Finset.subset_union_left).trans (cf.mono Finset.subset_union_right)).mono Finset.subset_union_left
      |>.trans (bf.mono Finset.subset_union_right),recovered,(bf 2 (by decide)).trans vTop,
    fun i lt => (rest _ (by omega) (by omega)).trans (data i lt)⟩

end LinftySVP.Layered.Main.Impl.Merge.GuardRound
