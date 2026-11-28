import LinftySVP.Layered.Impl.Build.Row

/-! Uniform stop bounds for a placed call. No uniform bound is inferred from
a family of merely pointwise terminating traces. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning LinkedBounds
open private step_stops from LinftySVP.Layered.Impl.Build.Row

variable {ctl r : ℕ} {a b : Stmt} {s : State} {la lb : PMF (ℕ × State)}

def Bounded (ctl : ℕ) (c : Stmt) (s : State) (K : ℕ) (P : Memory → Prop) : Prop :=
  ∃ law, StopsWithin ctl c s law K ∧ ∀ z ∈ law.support, P z.2.mem

theorem Bounded.path {w : Window} {t : Text} {m : Memory} {k K : ℕ} {P : Memory → Prop}
    (s : State) (live : s.halted = false) (path : Steps w t s.mem m k) (bound : k ≤ K) (post : P m) :
    Bounded Main.ctl (lowered t) s K P := by
  obtain ⟨law,st,ret⟩ := step_stops s path live
  exact ⟨law,st.mono bound,fun z hz => (ret z hz) ▸ post⟩

theorem Bounded.seq {A B : ℕ} {P Q : Memory → Prop} (h : Bounded ctl a s A P)
    (f : ∀ t : State, t.halted = false → P t.mem → Bounded ctl b t B Q) :
    Bounded ctl (.seq a b) s (A+B) Q := by
  classical
  obtain ⟨law,st,post⟩ := h
  have runs (z) (hz : z ∈ law.support) := f z.2 (st.running z hz) (post z hz)
  let next (z : ℕ × State) := if hz : z ∈ law.support then (runs z hz).choose else PMF.pure z
  have spec (z) (hz : z ∈ law.support) : StopsWithin ctl b z.2 (next z) B ∧
      ∀ u ∈ (next z).support, Q u.2.mem := by simp only [next,dite_eq_left hz]; exact (runs z hz).choose_spec
  refine ⟨_,StopsWithin.seqWithFuel st next (fun z hz => (spec z hz).1),?_⟩
  intro u hu
  obtain ⟨z,hz,hu⟩ := (PMF.mem_support_bind_iff ..).mp hu
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  exact (spec z hz).2 v hv

theorem Bounded.yes {A : ℕ} {P : Memory → Prop} (live : s.halted = false) (pos : 0 < s.mem r)
    (arm : Bounded ctl a (testState r (s.pc+b.size+3) s) A P) :
    Bounded ctl (.ifPos r a b) s (1+A) P := by
  obtain ⟨law,st,hp⟩ := arm
  exact ⟨_,StopsWithin.ifTrueWithFuel live pos st,fun u hu => by
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu; exact hp z hz⟩

end LinftySVP.Layered.Main.Impl.Compose
