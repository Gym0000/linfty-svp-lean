import LinftySVP.Layered.Impl.Grid.Program

/-! Both exits that skip publication install the negative random tag, the
one-word packet length and its break, even in a non-root window. -/
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Model Kit

private theorem packet_ctl {w : Window} {m : Memory} {xs : List ℤ} (d : PacketData w xs m) :
    PacketData w xs (m.update ctl 1) := by
  have high := w.above
  have kept (i : ℕ) (h : i ≠ 256) : (m.update ctl 1) i=m i := by
    simp [Finsupp.update_apply,show ctl=256 from rfl,h]
  exact ⟨(kept 0 (by decide)).trans d.base,(kept 1 (by decide)).trans d.brkReg,
    (kept 2 (by decide)).trans d.top,(kept 257 (by decide)).trans d.brk,d.room,
    (kept _ (by omega)).trans d.head,fun i hi => (kept _ (by omega)).trans (d.word i hi)⟩

theorem timeout_run {w : Window} {m : Memory} {xs : List ℤ} (q : Fin 256) (success : Text)
    (data : PacketData w xs m) (nonempty : 0 < xs.length) (tag : m q.val=0) :
    let u := (evalBlock Gamma.timeoutOps m).update ctl 1
    Steps w (.ifPos q success (block Gamma.timeoutOps)) m u 10 ∧
      SameOutside (footprint w) m u ∧ PacketData w [-3] u := by
  have cap := data.room
  have high := w.above
  obtain ⟨path,frame,packet⟩ := Gamma.timeout_run data nonempty
  exact ⟨Steps.ifFalse (by omega) (by change 256 < w.hi; omega) (tag ▸ Nat.zero_le _) path,
    frame.update (Finset.mem_union_left _ (by decide)) 1,packet_ctl packet⟩

end LinftySVP.Layered.Main.Impl.Grid
