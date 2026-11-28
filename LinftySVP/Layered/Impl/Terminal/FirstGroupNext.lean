import LinftySVP.Layered.Impl.Terminal.OriginalDirectory
import LinftySVP.Layered.Impl.Terminal.BeginGroupRaw

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Directory Search.Terminal

def groupFuel (T : ℕ) := 21*T+86

private theorem ready_transfer {s n i len ls fee : ℕ} {m : Memory} (h : GroupCount.Ready s n i len ls fee m) (low : 257<s) :
    GroupCount.Ready s n i len ls fee (m.update ctl 1) := by
  obtain ⟨⟨a,b,c,d⟩,e,f,g,k,l⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := omega) [Finsupp.update_apply,show ctl=256 by rfl, *] <;> (repeat' split) <;> omega

end LinftySVP.Layered.Main.Impl.Terminal.Termination
