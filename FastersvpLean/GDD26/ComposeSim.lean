import FastersvpLean.GDD26.ComposeBase

/-!
# GDD26: execution of relocated ordinary instruction blocks

## Modelling notes

This module uses the unchanged natural-address word RAM. A block is embedded at a
fixed code offset and its memory addresses are interleaved in one of three lanes.
The simulations below cover ordinary instructions, including scaled loads/stores
and conditional branches. Oracle calls, halts, and branches leaving the source
block need the separate call/return and epilogue simulations. These are operational
consequences of the unnumbered computational model in Appendix C.1.1, rather than
additional numbered paper lemmas.
-/

noncomputable section
namespace FasterSVP.GDD26.WordRAM.Compose

/-- An instruction with the ordinary `Instr.exec` step semantics. -/
def Ordinary (i : Instr) : Prop :=
  i ≠ .halt ∧ (∀ d, i ≠ .randBit d) ∧ (∀ a, i ≠ .oracle a)

/-- Appendix C.1.1: "Time counts word operations."
An ordinary instruction advances deterministically according to `Instr.exec`. -/
theorem stepFn_of_ordinary (w : ℕ) (O : Oracle) (P : Program) (s : State)
    (i : Instr) (hh : s.halted = false) (hi : P[s.pc]? = some i)
    (hreg : Ordinary i) :
    stepFn w O P s = s.advance w (i.exec w s.pc s.mem).1
      (i.exec w s.pc s.mem).2 false := by
  rcases hreg with ⟨hn, hr, ho⟩
  cases i <;> simp_all [stepFn]

end FasterSVP.GDD26.WordRAM.Compose
