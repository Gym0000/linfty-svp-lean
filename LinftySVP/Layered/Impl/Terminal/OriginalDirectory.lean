import LinftySVP.Layered.Impl.Terminal.FirstPass

/-! Execute from any represented nonempty original packet inside the entire
frozen terminal program, up to its first terminalNext. The bound is chosen
before the caller, starting PC, old scratch words or placement limit. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Directory

def firstBody (s : Image) : Text := .seq (s.part .terminalQuery) (.seq (firstCall s) (.seq (livePart s) (s.part .terminalNext)))

end LinftySVP.Layered.Main.Impl.Terminal.Termination
