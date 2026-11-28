import LinftySVP.Layered.Impl.Terminal.RawPath

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit Compose
open private Termination.combine Termination.enlarge Termination.accommodates Termination.envelope from LinftySVP.Layered.Impl.Terminal.RawPath

/-- A deterministic path with its exact common step count. The existential
envelope is used only for the selector-independent stopping row. -/
def FuelPath (t : Text) (m u : Memory) (k : ℕ) := ∃ w : Window, Steps w t m u k

theorem FuelPath.seq {a b m u v k j} (p : FuelPath a m u k) (q : FuelPath b u v j) : FuelPath (.seq a b) m v (k+j) := by
  obtain ⟨w,r⟩ := p; obtain ⟨e,s⟩ := q
  obtain ⟨x,y,z,t⟩ := Termination.combine w e
  exact ⟨_,(Termination.enlarge r x z).seq (Termination.enlarge s y t)⟩

theorem FuelPath.done {r : Fin 256} (b : Text) {m : Memory} (off : ¬0 < m r.val) :
    FuelPath (.whilePos r b) m (m.update ctl 1) 3 := (RawPath.done off).realize

theorem FuelPath.more {r : Fin 256} {b m u v k j} (p : FuelPath b m u k) (on : 0 < m r.val)
    (tail : FuelPath (.whilePos r b) (u.update ctl 1) v j) : FuelPath (.whilePos r b) m v (1+k+2+j) := by
  obtain ⟨w,first⟩ := p; obtain ⟨e,last⟩ := tail
  obtain ⟨x,y,z,t⟩ := Termination.combine w e
  let both := Termination.envelope (max w.hi e.hi) (max w.width e.width)
  obtain ⟨c,d,reg,word⟩ := Termination.accommodates both (m r.val)
  exact ⟨_,Steps.whileMore on reg word (Termination.enlarge first (x.trans c) (z.trans d))
    (Termination.enlarge last (y.trans c) (t.trans d))⟩

theorem FuelPath.bounded {t : Text} {st : State} {m : Memory} {k K : ℕ} {P : Memory → Prop}
    (path : FuelPath t st.mem m k) (live : st.halted=false) (bound : k≤K) (mem : P m) : Bounded ctl (lowered t) st K P := by
  obtain ⟨e,p⟩ := path; exact Bounded.path st live p bound mem

end LinftySVP.Layered.Main.Impl.Terminal.Termination
