import LinftySVP.Layered.Impl.Terminal.FuelPath
import LinftySVP.Layered.Impl.Terminal.End

/-! Packet publication takes exactly the same number of instructions for
all possible incumbent words. The copy reads and writes the original
addresses even when the proof of termination uses a larger word width. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

theorem end_fuel {w : Window} {m : Memory} {src : ℕ} {ws : List ℤ} {tag : ℤ}
    (h : End.Input w src ws tag m) (low : w.ptr+2 ≤ src) (cap : src+ws.length ≤ w.hi) :
    ∃ u, FuelPath terminalEnd m u (8*ws.length+12) ∧ SameOutside (footprint w) m u ∧ PacketData w (tag::ws) u := by
  let e : Window := {w with width := bits tag+(ws.map bits).sum}
  have entry : End.Input e src ws tag m := ⟨h.base,h.breakReg,h.top,h.source,h.count,h.status,h.stored⟩
  have word (x : ℤ) (ix : x ∈ ws) : bits x ≤ (e.env 0).width := by
    have := List.le_sum_of_mem (List.mem_map.mpr ⟨x,ix,rfl⟩ : bits x ∈ ws.map bits)
    change bits x ≤ bits tag+(ws.map bits).sum+_+2; omega
  obtain ⟨u,run,f,o⟩ := end_path entry low cap word (by (change bits tag ≤ bits tag+_+_+2; omega))
  exact ⟨u,⟨e,run⟩,f,⟨o.base,o.brkReg,o.top,o.brk,o.room,o.head,o.word⟩⟩

theorem end_back {w : Window} {m : Memory} {src : ℕ} {ws : List ℤ} {tag : ℤ}
    (h : End.Input w src ws tag m) (high : 256 < src) : End.Input w src ws tag (m.update ctl 1) := by
  have same (a : ℕ) (ne : a≠256) : (m.update ctl 1) a=m a := by simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
  exact ⟨(same _ (by decide)).trans h.base,(same _ (by decide)).trans h.breakReg,
    (same _ (by decide)).trans h.top,(same _ (by decide)).trans h.source,
    (same _ (by decide)).trans h.count,(same _ (by decide)).trans h.status,fun i hi => (same _ (by omega)).trans (h.stored i hi)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
