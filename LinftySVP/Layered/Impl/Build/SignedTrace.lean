import LinftySVP.Layered.Impl.Build.PageTrace
import LinftySVP.Layered.Impl.Merge.Signed

/-! Signed-word blocks in the right-vector calculation use the same register
and addressed-heap views as the directory blocks. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.SignedTrace
open Algorithm Structured Kit PageTrace Merge.Signed
open Merge.Machine (Reg)

def destReg : Line → Reg
  | .lit d .. | .load d .. | .store d .. | .arith _ d .. => d

def advance (v : View) (i : Line) : View :=
  match i with
  | .store _ _ p n => ⟨v.reg,fun a => if a = p then n else v.heap a⟩
  | i => ⟨fun r => if r = destReg i then i.value else v.reg r,v.heap⟩

def legal (w : Window) (d : Finset ℕ) (v : View) (i : Line) : Prop :=
  let fits (z : ℤ) := bits z ≤ (w.env 0).width
  i.dest ∈ d ∧ match i with
  | .lit _ n => fits n
  | .arith _ _ a b x y => v.reg a = x ∧ v.reg b = y ∧ fits x ∧ fits y
  | .load _ r p z => v.reg r = p ∧ v.heap p = z ∧ 257 ≤ p ∧ p < w.hi ∧ fits z
  | .store r a p z => v.reg r = p ∧ v.reg a = z ∧ 257 ≤ p ∧ p < w.hi ∧ fits z

private theorem single {v m w d i} (eqn : Agrees m v) (h : legal w d v i) :
    Line.allowed w d m i ∧ Agrees (i.put m) (advance v i) := by
  obtain ⟨reg,heap⟩ := eqn
  obtain ⟨dst,h⟩ := h
  constructor
  · refine ⟨dst,?_⟩
    cases i <;> simp only [reg] <;> dsimp only at h ⊢
    all_goals first | exact h | exact ⟨h.1,(heap _ h.2.2.1).trans h.2.1,h.2.2.2⟩ |
      exact ⟨h.1,h.2.1,h.2.2.2⟩
  · cases i with
    | store p r a n =>
      constructor
      · intro t; have := t.isLt
        simp [advance,Line.put,Line.dest,Finsupp.update_apply,show t.val ≠ a by omega,reg]
      · intro j hj
        simp [advance,Line.put,Line.dest,Line.value,Finsupp.update_apply,heap _ hj]
    | _ =>
      constructor
      · intro r; simp [advance,destReg,Line.put,Line.dest,Finsupp.update_apply,Fin.ext_iff,reg]
      · intro p hp
        have ne (r : Reg) : p ≠ r.val := by have := r.isLt; omega
        simp [advance,Line.put,Line.dest,Finsupp.update_apply,heap _ hp,ne]

def check (w : Window) (d : Finset ℕ) : List Line → View → Prop
  | [], _ => True
  | i :: is, v => legal w d v i ∧ check w d is (advance v i)

def result : List Line → View → View
  | [], v => v
  | i :: is, v => result is (advance v i)

private theorem sound {w d tr m v} (a : Agrees m v) (h : check w d tr v) :
    Merge.Signed.valid w d tr m ∧ Agrees (replay tr m) (result tr v) := by
  induction tr generalizing m v with
  | nil => exact ⟨trivial,a⟩
  | cons i is ih =>
    obtain ⟨leg,next⟩ := single a h.1
    obtain ⟨tail,last⟩ := ih next h.2
    exact ⟨⟨leg,tail⟩,last⟩

theorem run {w d tr m} (hi : ctl < w.hi) (ok : check w d tr (initial m)) :
    let ops := tr.map Line.op
    let z := evalBlock ops m
    Steps w (block ops) m z tr.length ∧ SameOutside d m z ∧ Agrees z (result tr (initial m)) := by
  obtain ⟨good,last⟩ := sound (m := m) ⟨fun _ => rfl,fun _ _ => rfl⟩ ok
  obtain ⟨safe,wr,ev⟩ := Merge.Signed.trace hi good
  exact ⟨by simpa only [List.length_map] using Steps.block _ safe,evalBlock_frame wr,ev ▸ last⟩

end LinftySVP.Layered.Main.Impl.Build.SignedTrace
