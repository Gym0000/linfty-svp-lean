import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLParts
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLHit

/-! The LLL kernel with the swap branch discharged (`hitT`): what remains is
the start phase, the bad-pair choice at each visited state, and the explicit
word widths of the visited states. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern
open SlideMemory (Slice Known reg field change basis)

/-- The remaining obligations of the LLL kernel after `hitT`. -/
structure LLLRest (T X p m d : ℕ) (hp : 257<p) (B : Mat m d) : Prop where
  start : TPath T X LLL.startCode
    ((LLL.layout p m d hp (fun _ => none)).store (LLL.headers p m d) (LLL.bare B).grid)
    ((LLL.layout p m d hp (fun _ => none)).store
      (LLL.active p m d (LLL.initialFuel B) (arithmeticFee (LLL.initialWidth B)+1) (LLL.initialWidth B) (C5.width B))
      (LLL.initialData B 1).grid)
  choose : ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    let h₂ := Function.update (Function.update (LLL.active p m d (n+1) (ops+1) pk (C5.width B)) (50 : Port)
      (some (C5.width A : ℤ))) (60 : Port) (some (C5.width A : ℤ))
    TPath T X LLLCache.code ((LLL.layout p m d hp (fun _ => none)).store h₂ (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.tagged h₂ (LLLCache.tagValue (reduceSuffix A 0)))
        (LLL.reducedData A U).grid)
  widths : ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    ∃ W W', VisitWidths X W W' B A U ops pk

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
