import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedChildStartV3
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumPopCreditV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open private MV.Enum.around_bound from LinftySVP.Layered.Impl.ReduceBasis.MVEnumPopCreditV2
set_option linter.unusedSimpArgs false

private theorem enumTableSize {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (k : ℕ) (A : Table d) :
    (enumerateLoop B V t k A).out.size=A.size := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    cases e : (popIndex B t A).out with
    | none => rw [Enum.stopped_model B V t k A e]
    | some x =>
      obtain ⟨j,q,z⟩ := x
      rw [Enum.more_model B V t k A j q z e]
      exact (ih _).trans (MV.Enum.around_bound B V t A j q z).1

theorem enumListLength {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : (enumerate B V t).out.length≤2^d := by
  rw [Enum.model,Enum.from_model]
  let z := (cvp B V t).out
  let A := (Enum.enumeration B V t z).out
  have sz : A.size=2^d := (enumTableSize B t V _ (Enum.seedTable z)).trans (by simp [Enum.seedTable])
  have card : (tableValues A).length≤A.size := by simpa only [tableValues,← Array.length_toList] using List.length_filterMap_le (fun x => Option.map Prod.fst x) A.toList
  exact card.trans sz.le

noncomputable def childWords {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i ops pk : ℕ) :=
  max (childStartWords B i) (max (UniformVEnumIn.enumWords (initCols B) (Layer.targetValue B i) V ops pk) (width B).size)

noncomputable def childSteps {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n i ops pk : ℕ) :=
  childStartSteps B i + (UniformVEnumIn.enumSteps (initCols B) (Layer.targetValue B i) V p s
    (Layer.pointAt tb (r+1) n) vp (Layer.scratch tb m (r+1) n) ops pk + 7)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
