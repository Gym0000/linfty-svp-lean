import LinftySVP.Layered.Impl.Gamma.Draw

/-! The leaf uses the verified coordinate sampler with its bank at 240–255.
Both bank layouts lower to the same text, including the control cell at 256. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Draw

open Algorithm Structured Model
open scoped Classical

open LinftySVP.Layered.Pilot

abbrev code : Text := Gamma.Draw.code

structure Parameters where
  ptr : CoordinateDraw.Port → ℕ
  old : ℤ
  m : ℕ
  r : ℕ
  positive : 0 < m

def Parameters.pilot (c : Parameters) : CoordinateDraw.Params :=
  ⟨⟨240, c.ptr, c.old⟩, c.m, c.r, c.positive⟩

/-- The caller initializes the sampler bank and four disjoint cells before
entering this fragment. Its output word may initially hold any integer. -/
abbrev port (c : Parameters) : Protocol :=
  ⟨Unit, ℤ, fun _ => CoordinateDraw.pre c.pilot (c.m, c.r), CoordinateDraw.post c.pilot,
    CoordinateDraw.decode c.pilot, fun _ => CoordinateDraw.model (c.m, c.r)⟩

/-- Word zero is a rejection timeout; a positive word carries the one-based digit. -/
def decodeUniform (m : ℕ) (z : ℤ) : Answer ℕ :=
  if 0 < z ∧ z.toNat - 1 < m then .ok (z.toNat - 1) else .error .random

theorem uniform_value (m r : ℕ) :
    (uniform m r).value = (CoordinateDraw.model (m, r)).value.map (decodeUniform m) :=
  value_mapC _ _

end LinftySVP.Layered.Main.Impl.Leaf.Draw
