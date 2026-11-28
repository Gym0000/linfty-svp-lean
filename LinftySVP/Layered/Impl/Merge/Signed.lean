import LinftySVP.Layered.Impl.Merge.Words

/-! Annotations for signed loads, stores and arithmetic. Each proof checks
only the actual operands of a block, including the effective heap addresses. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Signed
open Algorithm Structured Kit
open Machine (Reg)

inductive Line
  | lit (d : Reg) (v : ℤ)
  | arith (kind : Layered.Refines.Arithmetic) (d a b : Reg) (x y : ℤ)
  | load (d r : Reg) (p : ℕ) (v : ℤ)
  | store (r s : Reg) (p : ℕ) (v : ℤ)

namespace Line
abbrev add := arith .add
abbrev sub := arith .sub
abbrev mul := arith .mul
abbrev div := arith .ediv
abbrev mod := arith .emod

def op : Line → Named.Op Reg
  | .lit d x => .const d x
  | .arith kind d a b _ _ => match kind with
    | .add => .add d a b | .sub => .sub d a b | .mul => .mul d a b
    | .ediv => .ediv d a b | .emod => .emod d a b
  | .load d r .. => .load d r
  | .store r s .. => .store r s

def dest : Line → ℕ
  | .lit d _ | .arith _ d .. | .load d .. => d.val
  | .store _ _ p _ => p
def value : Line → ℤ
  | .lit _ v | .load _ _ _ v | .store _ _ _ v => v
  | .arith a _ _ _ x y => a.eval x y

def put (l : Line) (m : Memory) := m.update l.dest l.value

def allowed (w : Window) (d : Finset ℕ) (m : Memory) (l : Line) := l.dest ∈ d ∧ match l with
  | .lit _ z => bits z ≤ (w.env 0).width
  | .arith _ _ a b x y => m a.val = x ∧ m b.val = y ∧ bits x ≤ (w.env 0).width ∧ bits y ≤ (w.env 0).width
  | .load _ r p x => m r.val = p ∧ m p = x ∧ p < w.hi ∧ bits x ≤ (w.env 0).width
  | .store r s p x => m r.val = p ∧ m s.val = x ∧ p < w.hi ∧ bits x ≤ (w.env 0).width

theorem sound {w d m l} (room : 256 < w.hi) (ok : allowed w d m l) :
    (∀ r, l.op.lower bank 0 ≠ .fairBit r) ∧ safeOp w m (l.op.lower bank 0) ∧
    (l.op.lower bank 0).writeAddress m ∈ d ∧ (l.op.lower bank 0).eval m false = l.put m := by
  have small (r : Reg) : r.val < w.hi := r.isLt.trans room
  obtain ⟨inside,ok⟩ := ok
  cases l with
  | lit d z =>
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands]
  | arith k d a b x y =>
    obtain ⟨ra,rb,wx,wy⟩ := ok
    cases k <;> simp_all [op,dest,put,value,Layered.Refines.Arithmetic.eval,safeOp,
      Named.Op.lower,bank,Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands]
  | load d r p z | store r d p z =>
    obtain ⟨rp,rv,bound,word⟩ := ok
    have addr : addressBits p ≤ (w.env 0).width := Rank.address_word w bound.le
    simp_all [op,dest,put,value,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Op.writeAddress,memoryAddresses,operands]

end Line

def replay : List Line → Memory → Memory
  | [], m => m
  | i::is, m => replay is (i.put m)
def valid (w : Window) (d : Finset ℕ) : List Line → Memory → Prop
  | [], _ => True
  | i::is, m => i.allowed w d m ∧ valid w d is (i.put m)

theorem trace {w d xs m} (room : 256 < w.hi) (ok : valid w d xs m) :
    safeBlock w (xs.map Line.op) m ∧ writesIn d (xs.map Line.op) m ∧
      evalBlock (xs.map Line.op) m = replay xs m := by
  induction xs generalizing m with
  | nil => exact ⟨trivial,trivial,rfl⟩
  | cons i xs ih =>
    obtain ⟨det,safe,write,eqn⟩ := Line.sound room ok.1
    obtain ⟨ss,ww,tt⟩ := ih ok.2
    simp only [List.map_cons,safeBlock,writesIn,evalBlock,replay,eqn]
    exact ⟨⟨det,safe,ss⟩,⟨write,ww⟩,tt⟩

/-- Real blocks split at any operation boundary, preserving the initial
memory that the second annotation observes. -/
theorem eval_append (xs ys : Ops) (m : Memory) :
    evalBlock (xs++ys) m = evalBlock ys (evalBlock xs m) := by
  induction xs generalizing m with | nil => rfl | cons x xs ih => exact ih _

theorem safe_append {w xs ys m} (hx : safeBlock w xs m) (hy : safeBlock w ys (evalBlock xs m)) :
    safeBlock w (xs++ys) m := by
  induction xs generalizing m with
  | nil => exact hy
  | cons x xs ih => exact ⟨hx.1,hx.2.1,ih hx.2.2 hy⟩

end LinftySVP.Layered.Main.Impl.Merge.Signed
