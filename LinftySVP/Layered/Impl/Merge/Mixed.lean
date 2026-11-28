import LinftySVP.Layered.Impl.Merge.Signed

/-! A wire block can interleave small natural addresses and counters with
signed payloads whose numerical magnitude exceeds the heap endpoint. -/
namespace LinftySVP.Layered.Main.Impl.Merge.Mixed
open Algorithm Structured Kit
noncomputable section

inductive Line
  | small (i : Words.Instruction)
  | word (i : Signed.Line)

namespace Line
def op : Line → Named.Op Machine.Reg | .small i => i.op | .word i => i.op
def put : Line → Memory → Memory | .small i => i.put | .word i => i.put
def legal (w : Window) (d : Finset ℕ) (m : Memory) : Line → Prop
  | .small i => i.legal w d m | .word i => i.allowed w d m

theorem sound {w d m i} (room : 256 < w.hi) (safe : legal w d m i) :
    (∀ r, i.op.lower bank 0 ≠ .fairBit r) ∧ safeOp w m (i.op.lower bank 0) ∧
    (i.op.lower bank 0).writeAddress m ∈ d ∧ (i.op.lower bank 0).eval m false = i.put m := by
  cases i with | small i => exact Words.Instruction.sound room safe | word i => exact Signed.Line.sound room safe
end Line

def replay : List Line → Memory → Memory | [], m => m | i::xs, m => replay xs (i.put m)
def valid (w : Window) (d : Finset ℕ) : List Line → Memory → Prop
  | [], _ => True | i :: xs, m => i.legal w d m ∧ valid w d xs (i.put m)

theorem trace {w d xs m} (room : 256 < w.hi) (ok : valid w d xs m) :
    safeBlock w (xs.map Line.op) m ∧ writesIn d (xs.map Line.op) m ∧ evalBlock (xs.map Line.op) m = replay xs m := by
  induction xs generalizing m with
  | nil => exact ⟨trivial,trivial,rfl⟩
  | cons i xs ih =>
    obtain ⟨det,safe,write,eqn⟩ := Line.sound room ok.1
    obtain ⟨s,f,v⟩ := ih ok.2
    simp only [List.map_cons,safeBlock,writesIn,evalBlock,replay,eqn]
    exact ⟨⟨det,safe,s⟩,⟨write,f⟩,v⟩

end
end LinftySVP.Layered.Main.Impl.Merge.Mixed
