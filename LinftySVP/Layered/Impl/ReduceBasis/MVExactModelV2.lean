import LinftySVP.Layered.Impl.ReduceBasis.MVConditionShortRenamedV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicProviderV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionFixedTop
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortFundedV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5
open private C5.tidy_unit C5.return_unit_all C5.install_unit_all C5.combine_unit C5.embed_unit
  C5.fold_out_invariant C5.matRead from LinftySVP.Layered.Proofs.C5.Slide

/-- Every descending prefix keeps an integral unit change, including a count
larger than the rank. The short child therefore receives the v2 call domain. -/
theorem step_unit {m d} (B : Mat m d) (U : Change d) (unit : IsUnit U.det)
    (r : ℕ) (inside : r ≤ d) : IsUnit (conditionAt B U r).out.det := by
  by_cases small : r < 4 <;>
    simp only [conditionAt, Bind.bind, C5.matRead, small, ↓reduceIte] <;>
    apply C5.tidy_unit _ (C5.combine_unit unit (C5.embed_unit (r := r) 0 (by omega) _ ?_)) <;>
    exact C5.combine_unit (C5.return_unit_all _ (C5.install_unit_all _ _)) (lll_unit _)

theorem prefix_unit {m d} (B : Mat m d) (count : ℕ) :
    IsUnit (conditionPrefix B count).out.det := by
  simp only [conditionPrefix, Bind.bind]
  apply C5.fold_out_invariant _ _ (fun U : Change d => IsUnit U.det)
  · intro i hi U hu
    have lt := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi))
    exact step_unit B U hu (i+1) (by omega)
  · exact lll_unit B

theorem prefix_saturated {m d} (B : Mat m d) (count : ℕ) (enough : d ≤ count) :
    conditionPrefix B count = conditioner B := by
  simp [conditionPrefix, conditioner, List.take_of_length_le, enough]

/-- The published cslide return is sufficient; no separate short-return
assumption is exported by the exact lane. -/
theorem short_returns (hb : SlideOracleV2.BasicResources) :
    SlideOracleV2.ShortReturns (SlideOracleV2.basicProvider hb) :=
  SlideVisitV2.returns (SlideOracleV2.basicProvider hb)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
