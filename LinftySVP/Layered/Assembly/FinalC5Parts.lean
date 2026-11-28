import LinftySVP.Layered.Assembly.FinalC5
import LinftySVP.Layered.Impl.ReduceBasis.TopDischarge
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPlacedV4
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePackage
import LinftySVP.Layered.Impl.ReduceBasis.TopFillQuery
import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortRoot
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishClosed

/-! Final glue for C5: the main theorem from the parts collected in `C5OpenParts`,
stated in exactly the shapes in which their proofs deliver them. Everything else in
`C5Remaining` (wrapper, frame, install) is proved before this file. -/
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit
open Impl.ReduceBasis

/-- The C5 obligations taken as parameters here. They are discharged step by step by
`main_of_parts₂`, `main_of_runs`, `main_of_final`, `main_of_two` and `main_of_short`:
* the exact provider `reserved_exact r runs` (reservations as data and their runs);
* its reservation law `physical` on admissible inputs and the polynomial size law `poly`;
* the per-tour page execution of the large short placements. -/
structure C5OpenParts where
  r : MV.Exact.Reservations
  runs : MV.Exact.ReservedRuns r
  cells : ℕ → ℕ → ℕ → ℕ
  words : ℕ → ℕ → ℕ → ℕ
  physical : ShortPage.Physical (MV.Exact.reserved_exact r runs) cells words
  poly : ShortPage.ChildPolynomial cells words
  tours : ShortPage.TourResources (MV.Exact.reserved_exact r runs)

theorem c5Remaining_of_parts (P : C5OpenParts) :
    Top.C5Remaining (MV.Exact.reserved_exact P.r P.runs) where
  direct := Placements.directPlacements_of_relative (ShortPage.relativeProvider_of_package P.physical P.poly)
  short := ShortPage.shortPlacements_of_package P.physical P.poly P.tours
  wrapper := Top.queryWrapper_proved
  frame := Top.shortFrame_proved
  install := Top.installRules4

/-- Theorem 1.1's specification for the concrete compiled program, from the C5 parts. -/
theorem main_of_parts (P : C5OpenParts) :
    InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) := by
  obtain ⟨row, h⟩ := Top.concrete_of_remaining (MV.Exact.reserved_exact P.r P.runs) rfl (c5Remaining_of_parts P)
  exact main_of_C5 Impl.ReduceBasis.reduceBasis row h

end LinftySVP.Layered.Main.Assembly
