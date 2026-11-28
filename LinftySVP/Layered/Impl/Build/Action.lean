import LinftySVP.Layered.Impl.Build.Layout
import LinftySVP.Layered.Impl.Merge.Words

/-! Reload the two branch flags from the live stack page after an arbitrary child call. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open Merge.Words

def actionOps : Ops := [.const 9 1,.load 10 0,.add 10 0 10,.add 10 10 9,.load 11 10,
  .const 12 8,.add 10 11 12,.load 5 10,.add 10 10 9,.load 6 10]
def treeAction : Text := block actionOps
def treeNext : Text := .skip
def treeEnd : Text := .skip

def actionWrites : Finset ℕ := {5,6,9,10,11,12}

private theorem action_flags {w : Window} {m : Memory} (len p l r : ℕ)
    (ptr : m 0 = w.ptr) (hdr : m w.ptr = len) (frame : m (w.ptr+len+1) = p)
    (left : m (p+8) = l) (right : m (p+9) = r)
    (lo : w.ptr ≤ p) (headroom : w.ptr+len+1 < w.hi) (high : p+9 < w.hi)
    (lb : l ≤ 1) (rb : r ≤ 1) :
    let z := evalBlock actionOps m
    Steps w treeAction m z 10 ∧ SameOutside actionWrites m z ∧ z 5 = l ∧ z 6 = r := by
  have above := w.above
  let lines : List Instruction := [.lit 9 1,.load 10 0 w.ptr len,.add 10 0 10 w.ptr len,
    .add 10 10 9 (w.ptr+len) 1,.load 11 10 (w.ptr+len+1) p,.lit 12 8,
    .add 10 11 12 p 8,.load 5 10 (p+8) l,.add 10 10 9 (p+8) 1,.load 6 10 (p+9) r]
  have valid : Merge.Words.valid w actionWrites lines m := by
    simp (disch := omega) [lines,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.value,
      Instruction.dest,Finsupp.update_apply,actionWrites, *] <;> (repeat' apply And.intro) <;> first | assumption | omega | (split <;> omega)
  obtain ⟨safe,wr,eqn⟩ := Merge.Words.trace (by (change 256 < _; omega)) valid
  change evalBlock actionOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [eqn]
  simp [lines,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

theorem action_path {x : Ctx} {σ : Node x.a.n} {m : Memory} (good : σ.Good x) (h : AtTop x σ m) :
    let z := evalBlock actionOps m
    Steps x.w treeAction m z 10 ∧ SameOutside actionWrites m z ∧
      z 5 = leafFlag σ.top ∧ z 6 = shiftFlag σ.top := by
  let i := σ.ctx.length
  let p := x.slot i
  have depth := good.depth
  have cap := x.scalar_room (i := i) (by dsimp [i]; omega)
  have bound := x.child_room
  have before : x.base ≤ p := Nat.le_add_right ..
  have raw (l r : ℕ) (la : leafFlag σ.top = (l : ℤ)) (ra : shiftFlag σ.top = (r : ℤ))
      (lb : l ≤ 1) (rb : r ≤ 1) :=
    action_flags (w := x.w) (m := m) x.payload.length p l r h.baseReg h.parentHead h.pointer
      (h.leaf.trans la) (h.shift.trans ra) (x.slot_low i).le
      (by change x.base < x.w.hi; omega) (by (dsimp only [p]; omega)) lb rb
  cases ht : σ.top with
  | leaf => exact raw 1 0 (ht ▸ rfl) (ht ▸ rfl) le_rfl (by decide)
  | fresh => exact raw 0 1 (ht ▸ rfl) (ht ▸ rfl) (by decide) le_rfl
  | merge xs ys => exact raw 0 0 (ht ▸ rfl) (ht ▸ rfl) (by decide) (by decide)

end LinftySVP.Layered.Main.Impl.Build
