import LinftySVP.Algorithm.ReturningHorizonBounds
import LinftySVP.Implementation.MatrixParsingResources

/-! Placing a closed single-scale program immediately after its real
initializer. The coupling uses each sampled bit for both executions and
accounts for the larger absolute branch targets in the caller. -/

noncomputable section
set_option Elab.async false
namespace LinftySVP.Algorithm.W06PlacedRun
open Structured ReturningHorizonBounds

def placed (front body : Program) : Program :=
  front ++ body.map (relocate front.length)

theorem lookup (front body : Program) (pc : ℕ) :
    (placed front body)[front.length+pc]? = (body[pc]?).map (relocate front.length) := by
  unfold placed
  rw [List.getElem?_append_right (by omega : front.length ≤ front.length+pc)]
  simp

/-- Fixing the result of a randBit instruction gives a deterministic step.
In a deterministic instruction the supplied bit has no effect. -/
def stepBit (P : Program) (s : State) (b : Bool) : State :=
  if s.halted then s else
  match P[s.pc]? with
  | none => {s with halted := true}
  | some .halt => s.advance (instructionCost s.mem .halt) s.pc s.mem true
  | some (.randBit a) =>
      s.advance (instructionCost s.mem (.randBit a)) (s.pc+1)
        (s.mem.update a (if b then 1 else 0)) false
  | some i =>
      let r := i.exec s.pc s.mem
      s.advance (instructionCost s.mem i) r.1 r.2 false

theorem step_law (P : Program) (s : State) :
    coin.map (stepBit P s) = step P s := by
  change coin.map (fun b => stepBit P s b) = _
  cases hh : s.halted with
  | true => simp only [stepBit,step,FasterSVP.RAM.step,hh,↓reduceIte]; exact PMF.map_const _ _
  | false =>
    cases hi : P[s.pc]? with
    | none => simp only [stepBit,step,FasterSVP.RAM.step,hh,hi,Bool.false_eq_true,↓reduceIte]; exact PMF.map_const _ _
    | some i => cases i <;> simp only [stepBit,step,FasterSVP.RAM.step,hh,hi,Bool.false_eq_true,↓reduceIte,instructionCost] <;> exact PMF.map_const _ _

/-- The probability law of the pair is only used to prove the two
marginals and the pointwise charged simulation. -/
def joint (front body : Program) : ℕ → State → State → PMF (State × State)
  | 0,o,s => PMF.pure (o,s)
  | k+1,o,s => coin.bind fun b =>
      joint front body k (stepBit body o b) (stepBit (placed front body) s b)

theorem first (front body : Program) (k : ℕ) (o s : State) :
    (joint front body k o s).map Prod.fst = run body k o := by
  induction k generalizing o s with
  | zero => simp [joint,run,FasterSVP.RAM.run,PMF.pure_map]
  | succ k ih =>
    change (coin.bind _).map Prod.fst = (step body o).bind (run body k)
    rw [PMF.map_bind,←step_law,PMF.bind_map]
    exact congrArg (coin.bind ·) (funext fun b => ih _ _)

theorem second (front body : Program) (k : ℕ) (o s : State) :
    (joint front body k o s).map Prod.snd = run (placed front body) k s := by
  induction k generalizing o s with
  | zero => simp [joint,run,FasterSVP.RAM.run,PMF.pure_map]
  | succ k ih =>
    change (coin.bind _).map Prod.snd = (step (placed front body) s).bind _
    rw [PMF.map_bind,←step_law,PMF.bind_map]
    exact congrArg (coin.bind ·) (funext fun b => ih _ _)

end LinftySVP.Algorithm.W06PlacedRun
