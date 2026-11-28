import LinftySVP.Layered.Enumeration.Impl.Dispatch.Handoff
import LinftySVP.Layered.Enumeration.Impl.Dispatch.PrepareSeed

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

/-- The complete dispatch export, using the three frozen site contracts. -/
def dispatchExport : DispatchExport :=
  dispatchExportOfPreparation ⟨prepare_seed_packet, prepare_small⟩

end LinftySVP.Layered.Enumeration.Impl.Dispatch
