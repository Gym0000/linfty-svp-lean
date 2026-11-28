import LinftySVP.Layered.Impl.Merge.Words

/-! Check short address and directory blocks with separate register and heap views.
A heap annotation always lies above the register bank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.PageTrace
open Algorithm Structured Kit Merge.Words

structure View where
  reg : Reg → ℤ
  heap : ℕ → ℤ

def initial (m : Memory) : View := ⟨fun r => m r.val,fun p => m p⟩

def Agrees (m : Memory) (v : View) := (∀ r : Reg, m r.val = v.reg r) ∧
  ∀ p, 257 ≤ p → m p = v.heap p

def destReg : Instruction → Reg
  | .lit d .. | .load d .. | .store d .. | .add d .. | .sub d .. | .mul d .. | .div d .. | .mod d .. => d

def advance (v : View) (i : Instruction) : View :=
  match i with
  | .store _ _ p n => ⟨v.reg,fun a => if a = p then n else v.heap a⟩
  | i => ⟨fun r => if r = destReg i then i.value else v.reg r,v.heap⟩

def legal (w : Window) (d : Finset ℕ) (v : View) (i : Instruction) : Prop :=
  i.dest ∈ d ∧ match i with
  | .lit _ n => n ≤ w.hi
  | .add _ a b x y | .mul _ a b x y | .div _ a b x y | .mod _ a b x y =>
    v.reg a = x ∧ v.reg b = y ∧ x ≤ w.hi ∧ y ≤ w.hi
  | .sub _ a b x y => v.reg a = x ∧ v.reg b = y ∧ x ≤ w.hi ∧ y ≤ x
  | .load _ a p n => v.reg a = p ∧ v.heap p = n ∧ 257 ≤ p ∧ p < w.hi ∧ n ≤ w.hi
  | .store p a q n => v.reg p = q ∧ v.reg a = n ∧ 257 ≤ q ∧ q < w.hi ∧ n ≤ w.hi

private theorem single {v m w d i} (eqn : Agrees m v) (h : legal w d v i) :
    Instruction.legal w d m i ∧ Agrees (i.put m) (advance v i) := by
  obtain ⟨reg,heap⟩ := eqn
  obtain ⟨dest,h⟩ := h
  constructor
  · refine ⟨dest,?_⟩
    cases i <;> simp only [reg] <;> dsimp only at h ⊢
    all_goals first | exact h | exact ⟨h.1,(heap _ h.2.2.1).trans h.2.1,h.2.2.2⟩ |
      exact ⟨h.1,h.2.1,h.2.2.2⟩
  · cases i with
    | store p r a n =>
      constructor
      · intro t; have := t.isLt
        simp [advance,Instruction.put,Instruction.dest,Finsupp.update_apply,show t.val ≠ a by omega,reg]
      · intro j hj
        simp [advance,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply,heap _ hj]
    | _ =>
      constructor
      · intro r
        simp [advance,destReg,Instruction.put,Instruction.dest,Finsupp.update_apply,Fin.ext_iff,reg]
      · intro p hp
        have ne (r : Reg) : p ≠ r.val := by have := r.isLt; omega
        simp [advance,Instruction.put,Instruction.dest,Finsupp.update_apply,heap _ hp,ne]

def check (w : Window) (d : Finset ℕ) : List Instruction → View → Prop
  | [], _ => True
  | i :: is, v => legal w d v i ∧ check w d is (advance v i)

def result : List Instruction → View → View
  | [], v => v
  | i :: is, v => result is (advance v i)

private theorem sound {w d tr m v} (a : Agrees m v) (h : check w d tr v) :
    Merge.Words.valid w d tr m ∧ Agrees (replay tr m) (result tr v) := by
  induction tr generalizing m v with
  | nil => exact ⟨trivial,a⟩
  | cons i is ih =>
    obtain ⟨leg,next⟩ := single a h.1
    obtain ⟨tail,last⟩ := ih next h.2
    exact ⟨⟨leg,tail⟩,last⟩

theorem run {w d tr m} (hi : ctl < w.hi) (ok : check w d tr (initial m)) :
    let ops := tr.map Instruction.op
    let z := evalBlock ops m
    Steps w (block ops) m z tr.length ∧ SameOutside d m z ∧ Agrees z (result tr (initial m)) := by
  obtain ⟨good,last⟩ := sound (m := m) ⟨fun _ => rfl,fun _ _ => rfl⟩ ok
  obtain ⟨safe,wr,ev⟩ := Merge.Words.trace hi good
  exact ⟨by simpa only [List.length_map] using Steps.block _ safe,evalBlock_frame wr,ev ▸ last⟩

end LinftySVP.Layered.Main.Impl.Build.PageTrace
