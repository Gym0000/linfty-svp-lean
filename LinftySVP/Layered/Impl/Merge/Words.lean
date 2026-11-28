import LinftySVP.Layered.Impl.Merge.Rank

/-! Straight-line traces of nonnegative words. Each annotation binds actual
input cells and an effective write address. Interpreting a checked annotation
produces the compiled-block path and preserves every cell outside the writes. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Words
open Algorithm Structured Kit
abbrev Reg := Fin 256

inductive Instruction where
  | lit (d : Reg) (v : ℕ)
  | add (d a b : Reg) (x y : ℕ)
  | sub (d a b : Reg) (x y : ℕ)
  | mul (d a b : Reg) (x y : ℕ)
  | div (d a b : Reg) (x y : ℕ)
  | mod (d a b : Reg) (x y : ℕ)
  | load (d p : Reg) (a v : ℕ)
  | store (p s : Reg) (a v : ℕ)

namespace Instruction
def op : Instruction → Named.Op Reg
  | .lit d n => .const d n | .add d a b .. => .add d a b | .mul d a b .. => .mul d a b
  | .sub d a b .. => .sub d a b
  | .div d a b .. => .ediv d a b | .mod d a b .. => .emod d a b
  | .load d p .. => .load d p | .store p s .. => .store p s

def dest : Instruction → ℕ
  | .lit d .. | .add d .. | .sub d .. | .mul d .. | .div d .. | .mod d .. | .load d .. => d.val
  | .store _ _ a _ => a

def value : Instruction → ℕ
  | .lit _ v | .load _ _ _ v | .store _ _ _ v => v
  | .add _ _ _ x y => x+y
  | .mul _ _ _ x y => x*y
  | .sub _ _ _ x y => x-y
  | .div _ _ _ x y => x/y
  | .mod _ _ _ x y => x%y

def put (i : Instruction) (m : Memory) := m.update i.dest (i.value : ℤ)

def legal (w : Window) (d : Finset ℕ) (m : Memory) (i : Instruction) : Prop :=
  i.dest ∈ d ∧ match i with
  | .lit _ z => z ≤ w.hi
  | .add _ a b x y | .mul _ a b x y | .div _ a b x y | .mod _ a b x y => m a.val = x ∧ m b.val = y ∧ x ≤ w.hi ∧ y ≤ w.hi
  | .sub _ a b x y => m a.val = x ∧ m b.val = y ∧ x ≤ w.hi ∧ y ≤ x
  | .load _ p a v => m p.val = a ∧ m a = v ∧ a < w.hi ∧ v ≤ w.hi
  | .store p s a v => m p.val = a ∧ m s.val = v ∧ a < w.hi ∧ v ≤ w.hi

theorem sound {w d m i} (bankOK : ctl < w.hi) (h : legal w d m i) :
    (∀ r, i.op.lower bank 0 ≠ .fairBit r) ∧ safeOp w m (i.op.lower bank 0) ∧
    (i.op.lower bank 0).writeAddress m ∈ d ∧ (i.op.lower bank 0).eval m false = i.put m := by
  have low (r : Reg) : r.val < w.hi := r.isLt.trans bankOK
  have word {n : ℕ} (hn : n ≤ w.hi) : addressBits n ≤ (w.env 0).width := Rank.address_word w hn
  obtain ⟨inside,h⟩ := h
  cases i with
  | lit r v =>
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands]
  | add r a b x y | mul r a b x y | div r a b x y | mod r a b x y =>
    obtain ⟨ra,rb,wx,wy⟩ := h
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands]
  | sub r a b x y =>
    obtain ⟨ra,rb,wx,le⟩ := h
    have wy := word (le.trans wx)
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands,Nat.cast_sub le]
  | load r p a v | store p r a v =>
    obtain ⟨rp,rv,room,wv⟩ := h
    have aw := word room.le
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands]

end Instruction

def replay : List Instruction → Memory → Memory
  | [], m => m
  | i::xs, m => replay xs (i.put m)

def valid (w : Window) (d : Finset ℕ) : List Instruction → Memory → Prop
  | [], _ => True
  | i::xs, m => i.legal w d m ∧ valid w d xs (i.put m)

theorem trace {w d xs m} (bankOK : ctl < w.hi) (h : valid w d xs m) :
    safeBlock w (xs.map Instruction.op) m ∧ writesIn d (xs.map Instruction.op) m ∧
      evalBlock (xs.map Instruction.op) m = replay xs m := by
  induction xs generalizing m with
  | nil => exact ⟨trivial,trivial,rfl⟩
  | cons i xs ih =>
    obtain ⟨det,safe,write,eval⟩ := Instruction.sound bankOK h.1
    obtain ⟨ss,ww,ee⟩ := ih h.2
    simp only [List.map_cons,safeBlock,writesIn,evalBlock,replay,eval]
    exact ⟨⟨det,safe,ss⟩,⟨write,ww⟩,ee⟩

end LinftySVP.Layered.Main.Impl.Merge.Words
