import LinftySVP.Layered.Main.Interface

/-! The two grid ports share one rejection draw. The tag is one more than the
zero-based rank on success. A failed draw returns the same one-word packet in
both modes and retains exactly the draw's operation count. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Model

inductive Mode | root | shift deriving DecidableEq

def rootData {n} (B : RationalBasis n) (g : Model.Gamma n) (ell : ℚ) : GridData n :=
  ⟨g, ell, mesh B g.p ell⟩

def point {n} (d : GridData n) (rank : ℕ) : Vec n :=
  reduceCoset d.gamma.basis (fun i => d.delta * digit (period d) rank i.val)

def resultWords {n} (mode : Mode) (d : GridData n) (z : Vec n) : List ℤ :=
  match mode with
  | .root => 0 :: (gridWords d ++ wordsV z)
  | .shift => 0 :: wordsV z

def successFee (mode : Mode) (n S : ℕ) :=
  match mode with
  | .root => overhead n S + overhead n S
  | .shift => overhead n S

def afterDraw {n} (mode : Mode) (S : ℕ) (d : GridData n) (tag : ℤ) : Comp (List ℤ) :=
  if 0 < tag ∧ tag.toNat-1 < (period d)^n then
    costed (successFee mode n S) (resultWords mode d (point d (tag.toNat-1)))
  else Comp.pure [-3]

def draw {n} (S : ℕ) (d : GridData n) := Pilot.CoordinateDraw.model ((period d)^n, attempts n S)

theorem shift_counted {n} (S : ℕ) (d : GridData n) :
    mapC (answerWords wordsV) (shift S d) = (draw S d).bind (afterDraw .shift S d) := by
  unfold shift andThen uniform mapC draw
  simp only [Comp.bind_assoc, Comp.pure_bind]
  congr 1
  funext z
  by_cases h : 0 < z ∧ z.toNat-1 < (period d)^n <;>
    simp [h, afterDraw, costed, successFee, resultWords, point, answerWords] <;> rfl

theorem root_counted {n} (B : RationalBasis n) (g : Model.Gamma n) (ell : ℚ) :
    let d := rootData B g ell
    mapC (answerWords fun dz => gridWords dz.1 ++ wordsV dz.2) (root B g ell) =
      (draw (inputSize B) d).bind (afterDraw .root (inputSize B) d) := by
  dsimp only
  unfold root shift andThen uniform mapC draw rootData
  simp only [Comp.bind_assoc, Comp.pure_bind]
  congr 1
  funext z
  by_cases h : 0 < z ∧ z.toNat-1 < (period (rootData B g ell))^n
  all_goals unfold rootData at h
  all_goals simp [h, afterDraw, costed, successFee, resultWords, point, answerWords] <;> rfl

end LinftySVP.Layered.Main.Impl.Grid
