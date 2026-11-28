import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerParts
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDone

/-! Uniform budget of the layer termination scan `Layer.doneBody`. Each slot
reads only its tag; an occupied slot additionally reads exactly its stored
coefficient vector (meter, score) and the fixed threshold pair. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedLayerDone
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick
open MV.Layer (doneItem doneBody doneRegs doneStepRegs doneAction boolWord donePrefix done_succ done_model
  done_item_path done_path)
set_option linter.unusedSimpArgs false

def DoneIn {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (tb p s : ℕ) (a : Memory) : Prop :=
  BasisAt B p s a ∧ a 152=(width B : ℤ) ∧ Literals a ∧ Slots.At A tb a ∧ a 186=(tb : ℤ) ∧ Rational.Pair a 218 lo

theorem DoneIn.keep {m d B lo A tb p s a b} {E : Finset ℕ} (h : @DoneIn m d B lo A tb p s a) (fr : SameOutside E a b)
    (bank : E⊆Face.bankArea) (regs : ∀ i∈({44,45,46,152,160,161,162,164,186,218,219} : Finset ℕ), i∉E) :
    DoneIn B lo A tb p s b :=
  ⟨h.1.keepBank fr bank (fun i hi => regs i (by simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢; omega)),
    (fr 152 (regs _ (by decide))).trans h.2.1,
    ⟨(fr 44 (regs _ (by decide))).trans h.2.2.1.1,(fr 45 (regs _ (by decide))).trans h.2.2.1.2.1,
      (fr 46 (regs _ (by decide))).trans h.2.2.1.2.2⟩,h.2.2.2.1.keep fr bank,(fr 186 (regs _ (by decide))).trans h.2.2.2.2.1,
    keepPair fr (regs _ (by decide)) (regs _ (by decide)) h.2.2.2.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedLayerDone
