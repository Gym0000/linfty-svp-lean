import LinftySVP.Layered.Main.Theorem
import LinftySVP.Layered.Assembly.FinalC5Two
import LinftySVP.Layered.Assembly.FinalC5One
import LinftySVP.Layered.Assembly.FinalC5Parts2
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinal
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedProviderV3
import LinftySVP.Layered.Impl.ReduceBasis.MVRankResult
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionInitial
import LinftySVP.Layered.Impl.ReduceBasis.MVExecutedCount
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReserveWordLaw

/-! The concrete `Obligations` record of Theorem 1.1, built from `ExactFinalParts`.
The enumeration theorem uses it as its base (`Enumeration/Assembly/Base.lean`). -/

noncomputable section

namespace LinftySVP.Layered.Main.Assembly

open LinftySVP LinftySVP.Algorithm
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Assembly
open LinftySVP.Layered.Main.Impl LinftySVP.Layered.Main.Impl.ReduceBasis
open LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open SlideMemory SlideShort C5
open scoped ENNReal

/-- Helper constructing the concrete `Obligations` record from `ExactFinalParts`. -/
def obligations_of_final (parts : ExactFinalParts) :
    { O : Obligations // program O = programOfC5 Impl.ReduceBasis.reduceBasis } :=
  let runs := reservedRuns_star_final parts
  let c5parts : C5OpenParts :=
    (C5OpenParts₂.mk reserveStar runs reserveCells reserveWords
      (reserve_physical runs) reserve_polynomial).toParts
  let hrem := Top.concrete_of_remaining (reserved_exact c5parts.r c5parts.runs) rfl
    (c5Remaining_of_parts c5parts)
  let pc := PendingCode₄.mk Impl.ReduceBasis.reduceBasis
  let kernels : PendingKernels₆ pc :=
    ⟨Classical.choose hrem, Classical.choose_spec hrem, terminalTerminatesAt₄ pc, terminalSim₄ pc⟩
  ⟨obligations₆ pc kernels, program_obligations₆_eq_programOfC5 pc kernels⟩

end LinftySVP.Layered.Main.Assembly
