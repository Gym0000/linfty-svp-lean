import LinftySVP.Layered.Impl.Kit
import LinftySVP.Layered.Pilot.CoordinateDraw

/-! The fixed bounded sampler used by Gamma. Its private register bank ends
at the caller's compiler control cell, so the lowered code can be inlined. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.Draw

open Algorithm Structured
open Pilot.CoordinateDraw (model ops pre post decode)

abbrev DrawReg := Pilot.CoordinateDraw.Reg
abbrev Params := Pilot.CoordinateDraw.Params

def reg (r : DrawReg) : Fin 256 :=
  ⟨240 + r.ctorIdx, by cases r <;> decide⟩

def code : Text := Pilot.CoordinateDraw.source.text.rename reg

theorem lowered_code :
    lowered code = Pilot.CoordinateDraw.source.text.lower Pilot.CoordinateDraw.bank 240 := by
  rfl

private def executionAt (c : Params) (base : c.base = 240) (L : ℕ) :
    Returning ctl (lowered code)
      (fun m => ∃ v, holds (Pilot.CoordinateDraw.pre c v) m) := by
  have control : c.ctl = ctl := by simp [Pilot.CoordinateDraw.Params.ctl, base]; rfl
  have text : Pilot.CoordinateDraw.source.text.lower Pilot.CoordinateDraw.bank c.base =
      lowered code := by rw [base, lowered_code]
  rw [← control, ← text]
  exact Pilot.CoordinateDraw.execution c L

def execution (c : Params) (base : c.base = 240) :
    Returning ctl (lowered code) (fun m => ∃ v, holds (pre c v) m) :=
  executionAt c base 0

theorem refinesAtPrice (c : Params) (base : c.base = 240) (L : ℕ) :
    Refines (execution c base) (pre c) (post c) (decode c) model (c.unit L) L c.env := by
  rcases c with ⟨⟨b, ptr, old⟩, m, r, positive⟩
  change b = 240 at base
  subst b
  exact Pilot.CoordinateDraw.refines ⟨⟨240, ptr, old⟩, m, r, positive⟩ L

theorem bound (c : Params) (base : c.base = 240) (s : State) :
    (execution c base).bound s ≤ ops c.m c.r := by
  rcases c with ⟨⟨b, ptr, old⟩, m, r, positive⟩
  change b = 240 at base
  subst b
  change 6 + (Pilot.CoordinateDraw.rounds m r * (26 + 3) + 3) + 9 ≤ ops m r
  unfold Pilot.CoordinateDraw.rounds ops
  ring_nf
  exact le_rfl

end LinftySVP.Layered.Main.Impl.Gamma.Draw
