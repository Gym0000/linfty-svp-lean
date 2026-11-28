import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticNat
import FastersvpLean.GDD26.ComposeCopyProof

/-!
# Execution certificates for multiword arithmetic

## Modelling notes

This module defines instruction traces for the GDD26 word RAM. Theorems
`Trace.trans`, `Trace.outside` and `Trace.bound` compose traces, show that memory
outside the write set is preserved, and bound the memory extent.
Appendix C.1.1 contains no numbered lemma for these certificates.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary.Machine

open WordRAM WordRAM.Compose

abbrev Memory := ℕ →₀ ℕ

/-- Cells outside an explicit set of destinations retain their old values. -/
def Outside (W : Finset ℕ) (M N : Memory) : Prop := ∀ a, a ∉ W → N a = M a

/-- A finite sequence of ordinary instructions with an intermediate space bound. -/
inductive Trace (w : ℕ) (C : Program) (B : ℕ) (W : Finset ℕ) :
    ℕ → Memory → ℕ → ℕ → Memory → Prop
  | nil (p M) : Trace w C B W p M 0 p M
  | cons {p M q N r R n} (i : Instr)
      (code : C[p]? = some i) (ordinary : Ordinary i)
      (effect : i.exec w p M = (q, N))
      (bound : usedCells N ≤ B) (frame : Outside W M N)
      (rest : Trace w C B W q N n r R) : Trace w C B W p M (n + 1) r R

/-- Appendix C.1.1: "Time counts word operations."
Concatenation adds the actual instruction counts. -/
theorem Trace.trans {w C B W p M n q N k r R}
    (h : Trace w C B W p M n q N) (h' : Trace w C B W q N k r R) :
    Trace w C B W p M (n + k) r R := by
  induction h with
  | nil => simpa using h'
  | cons i hc ho he hb hf ht ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Trace.cons i hc ho he hb hf (ih h')

/-- Appendix C.1.1: "Bounds hold on every execution."
A complete trace preserves every cell outside its destination set. -/
theorem Trace.outside {w C B W p M n q N} (h : Trace w C B W p M n q N) :
    Outside W M N := by
  induction h with
  | nil => intro _ _; rfl
  | cons _ _ _ _ _ hf _ ih => intro a ha; exact (ih a ha).trans (hf a ha)

/-- Appendix C.1.1: "Bounds hold on every execution."
The endpoint satisfies the intermediate address envelope. -/
theorem Trace.bound {w C B W p M n q N} (h : Trace w C B W p M n q N)
    (hm : usedCells M ≤ B) : usedCells N ≤ B := by
  induction h with
  | nil => exact hm
  | cons _ _ _ _ hb _ _ ih => exact ih hb

/-- Appendix C.1.1: "Bounds hold on every execution."
A trace can retain a larger destination set. -/
theorem Trace.weaken {w C B W V p M n q N} (h : Trace w C B W p M n q N)
    (hWV : W ⊆ V) : Trace w C B V p M n q N := by
  induction h with
  | nil => exact .nil _ _
  | cons i hc ho he hb hf ht ih =>
      exact .cons i hc ho he hb (fun a ha => hf a (fun hw => ha (hWV hw))) ih

/-- Appendix C.1.1: "Bounds hold on every execution."
A write changes only its named destination. -/
theorem outside_update (W : Finset ℕ) (M : Memory) (a v : ℕ) (ha : a ∈ W) :
    Outside W M (M.update a v) := by
  intro b hb
  simp [Finsupp.update_apply, show b ≠ a by intro e; subst b; exact hb ha]

/-- Appendix C.1.1: "Bounds hold on every execution."
An unchanged memory satisfies every frame. -/
@[simp] theorem outside_refl (W : Finset ℕ) (M : Memory) : Outside W M M := by
  intro _ _; rfl

/-- A little-endian digit interval in a physical RAM lane. -/
def DigitsAt (r : ℕ) (xs : List Bool) (p : ℕ) (M : Memory) : Prop :=
  ∀ i (hi : i < xs.length), M (laneAddr r (p + i)) = digit xs[i]

end FasterSVP.GDD26.Lib.Binary.Machine
