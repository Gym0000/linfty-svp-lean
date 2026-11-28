import LinftySVP.Layered.Assembly.FinalC5Parts2
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservePackage

/-! Final glue, third form: instantiating `C5OpenParts₂` with the size package
of the concrete reservation `reserveStar` (`MVExactReservePackage.lean`) leaves
only `ReservedRuns reserveStar` (prefix path, front funding, prepared tail and
window execution of the exact provider). -/
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit
open Impl.ReduceBasis

theorem main_of_runs (runs : MV.Exact.ReservedRuns MV.Exact.reserveStar) :
    InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_parts₂ ⟨MV.Exact.reserveStar, runs, MV.Exact.reserveCells, MV.Exact.reserveWords,
    MV.Exact.reserve_physical runs, MV.Exact.reserve_polynomial⟩

end LinftySVP.Layered.Main.Assembly
