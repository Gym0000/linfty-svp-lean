import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnum
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCollect
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFragment
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBodyFeeV2

/-! Explicit budgets for the VEnum family (`Enum.body`, `Enum.collect`).
The address height is the end of the arena laid out by the caller. The
operand allowance is a function of data widths only (matrix, target,
facets, the model peak of the very enumeration, and the two ledger words)
plus `addressBits top + 2`. The step field is the largest real instruction
count over the admissible entries; it is bounded by the model work below. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-! ### Step fields from real instruction counts -/

/-- Largest real instruction count of `t` over the entries `P`. -/
noncomputable def stepsOf (t : Text) (P : Memory → Prop) : ℕ :=
  sSup {k | ∃ u, P u ∧ Executed.count t u = k}

theorem counts_bdd {t D P Q} (f : Fragment t D P Q) :
    BddAbove {k | ∃ u, P u ∧ Executed.count t u = k} := by
  obtain ⟨B,h⟩ := f
  refine ⟨B.steps,?_⟩
  rintro k ⟨u,hu,rfl⟩
  obtain ⟨v,j,st,hj,_,_⟩ := h B.window B.fits_window u hu
  rw [Executed.of_steps st]
  exact hj

/-- An existential fragment plus real runs in every window of the stated
height and operand width gives the explicit fragment. Frame, result and the
step bound come from the same deterministic execution. -/
theorem ofRuns {t D P Q T X} (old : Fragment t D P Q)
    (runs : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → ∃ v k, Steps w t u v k) :
    UniformPrepared.FragmentIn t D P Q ⟨stepsOf t P,T,X⟩ := by
  intro w fit u hu
  obtain ⟨v,k,st⟩ := runs w fit.1 fit.2 u hu
  have bdd := counts_bdd old
  obtain ⟨B,h⟩ := old
  obtain ⟨v',k',st',_,fr,q⟩ := h B.window B.fits_window u hu
  obtain rfl : v=v' := uniqueMemory st st'
  exact ⟨v,k,st,le_csSup bdd ⟨u,hu,Executed.of_steps st⟩,fr,q⟩

/-! ### Data widths -/

/-- Largest coefficient width in a list (zero for the empty list). -/
def coeffWords {d} (V : List (Coeff d)) : ℕ := (V.map zwidth).foldr max 0

theorem le_coeffWords {d} {V : List (Coeff d)} {z : Coeff d} (h : z∈V) : zwidth z ≤ coeffWords V := by
  induction V with
  | nil => cases h
  | cons x L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ### `Enum.body` -/

/-- Entry of the complete enumeration (identical to `UniformPreparedChild.EnumUniform`). -/
def enumPre {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk : ℕ)
    (a : Memory) : Prop :=
  Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ) ∧ Ledger a ops pk

/-- End of the arena `Ico zp (Enum.past zp m d)` written by `Enum.body`.
The matrix, target and facet list lie below `zp` by `Walk.Arrangement`. -/
def enumTop (m d zp : ℕ) : ℕ := Enum.past zp m d

/-- Width scale of one enumeration: input widths and the model peak. -/
def enumBase {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : ℕ :=
  width B+pwidth t+coeffWords V+(C5.enumerate B V t).peak

/-- Address-free operand allowance of `Enum.body`. The polynomial covers the
rational scores and facet ratios (`MV.scoreWidth m d W` is cubic in a common
width `W ≥ width B, pwidth x, zwidth z`) and their Euclidean normalization.
The last two terms are the bit lengths of the final ledger words (both
ledgers are monotone along the call). -/
def enumWords {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) : ℕ :=
  64*(enumBase B t V+4)^4+(ops+(C5.enumerate B V t).localOps).size+
    (max pk (C5.enumerate B V t).peak).size

noncomputable def enumSteps {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp ops pk : ℕ) : ℕ :=
  stepsOf Enum.body (enumPre B t V p s tp vp zp ops pk)

section
variable {m d : ℕ} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk : ℕ)

end

/-! ### `Enum.collect` -/

/-- Largest width of a stored coefficient vector. -/
def collectWords {d} (A : Table d) : ℕ := coeffWords (tableValues A)

section
variable {d : ℕ} (A : Table d) (tb out : ℕ)

end

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
