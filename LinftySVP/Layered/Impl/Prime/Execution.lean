import LinftySVP.Layered.Impl.Kit

/-! Returning a bounded physical result from a specified initial memory.
Intermediate memories can carry arbitrary caller data and random scratch. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Constructors Resources ResourceRulesReturning Kit
open scoped Classical

structure Execution {α : Type} (w : Window) (t : Text) (m : Memory) (K : ℕ) (model : PMF α)
    (decode : Memory → α) (post : Memory → Prop) where
  exec : Returning ctl (lowered t) (· = m)
  bounded : ∀ s, s.mem = m → exec.bound s ≤ K
  after : ∀ s, s.mem = m → ∀ z ∈ (exec.law s).support, post z.2.mem
  distribution : ∀ s, s.mem = m → (exec.law s).map (fun z => decode z.2.mem) = model
  time : ∀ L s, s.mem = m → s.halted = false → s.pc+(lowered t).size ≤ L →
    ∀ z ∈ (exec.law s).support, z.2.time ≤ s.time+w.unit L*K
  «prefix» : ∀ L prog s, s.mem = m → s.halted = false → At prog s.pc (fragment ctl (lowered t) s.pc) →
    s.pc+(lowered t).size ≤ L → ∀ cells width, w.hi ≤ cells → (w.env L).width ≤ width →
    Continues prog s (exec.law s) cells width

namespace Execution
variable {α β : Type} {w : Window} {t u : Text} {m v : Memory} {K J k : ℕ} {μ : PMF α}
variable {read : Memory → α} {out : Memory → Prop}

/-- Choose the certificate belonging to the actual reaching memory before
executing the next fixed text. The selected return is used for every field. -/
def select {P : Memory → Prop} (runs : ∀ m, P m → Returning ctl (lowered t) (· = m)) :
    Returning ctl (lowered t) P where
  law s := if h : P s.mem then (runs s.mem h).law s else PMF.pure (0,s)
  bound s := if h : P s.mem then (runs s.mem h).bound s else 0
  within := by intro s h; simpa only [dite_eq_left h] using (runs s.mem h).within s rfl
  return_pc := by intro s h; simpa only [dite_eq_left h] using (runs s.mem h).return_pc s rfl
  running := by intro s h; simpa only [dite_eq_left h] using (runs s.mem h).running s rfl
  correct := by
    intro prog s fuel h live place
    simpa only [dite_eq_left h] using (runs s.mem h).correct prog s fuel rfl live place

theorem select_law {P : Memory → Prop} (runs : ∀ m, P m → Returning ctl (lowered t) (· = m))
    (s : State) (h : P s.mem) : (select (t := t) runs).law s = (runs s.mem h).law s := by
  simp only [select,dite_eq_left h]

theorem select_bound {P : Memory → Prop} (runs : ∀ m, P m → Returning ctl (lowered t) (· = m))
    (s : State) (h : P s.mem) : (select (t := t) runs).bound s = (runs s.mem h).bound s := by
  simp only [select,dite_eq_left h]

private def endState (h : Steps w t m v k) (s : State) :=
  if hs : s.mem = m then (h s hs).choose else s

def deterministic (h : Steps w t m v k) (decode : Memory → α) (post : Memory → Prop) (hp : post v)
    (x : α) (hx : decode v = x) : Execution w t m k (PMF.pure x) decode post := by
  have done (s : State) (hs : s.mem = m) :
      (endState h s).mem = v ∧ (endState h s).pc = s.pc+(lowered t).size ∧
      (s.halted = false → (endState h s).halted = false) ∧ ∀ prog, s.halted = false →
        At prog s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L →
          Span w L prog s (endState h s) k := by
    simpa only [endState,dite_eq_left hs] using (h s hs).choose_spec
  let ret : Returning ctl (lowered t) (· = m) := {
    law := fun s => PMF.pure (k,endState h s)
    bound := fun _ => k
    within := by intro s _ z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact le_rfl
    return_pc := by intro s hs z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact (done s hs).2.1
    running := by intro s hs live z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact (done s hs).2.2.1 live
    correct := by
      intro prog s fuel hs live place enough
      rw [show fuel = k+(fuel-k) from (Nat.add_sub_of_le enough).symm,run_add,
        ((done s hs).2.2.2 prog live place _ le_rfl).run,PMF.pure_bind,PMF.pure_bind,Nat.add_sub_cancel_left] }
  refine ⟨ret,fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · intro s hs z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    change post (endState h s).mem
    rw [(done s hs).1]; exact hp
  · intro s hs
    change (PMF.pure (k,endState h s)).map _ = _
    simp only [PMF.pure_map,(done s hs).1,hx]
  · intro L s hs live place z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered t) s.pc
    have placed : At prog s.pc (fragment ctl (lowered t) s.pc) := by simpa [prog] using (At.self prog).right
    exact ((done s hs).2.2.2 prog live placed L place).time
  · intro L prog s hs live placed place cells width hc hw
    have span := (done s hs).2.2.2 prog live placed L place
    exact Continues.pure span.run (span.prefix.mono hc hw)

def seq (f : Execution w t m K μ read out) {g : α → PMF β} {dst : Memory → β} {endp : Memory → Prop}
    (next : ∀ v, out v → Execution w u v J (g (read v)) dst endp) :
    Execution w (.seq t u) m (K+J) (μ.bind g) dst endp := by
  let ret := select (t := u) (P := out) (fun v hv => (next v hv).exec)
  have eqn (s : State) (hs : out s.mem) : ret.law s = (next s.mem hs).exec.law s := by
    simp only [ret,select,dite_eq_left hs]
  let link : Next f.exec ret := ⟨fun _ => J, f.after, by
    intro s hs z hz
    have hv := f.after s hs z hz
    simpa only [ret,select,dite_eq_left hv] using (next _ hv).bounded z.2 rfl⟩
  refine ⟨link.exec,fun s hs => Nat.add_le_add_right (f.bounded s hs) J,?_,?_,?_,?_⟩
  · intro s hs z hz
    obtain ⟨v,hv,mapped⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨z,hz',rfl⟩ := (PMF.mem_support_map_iff ..).mp mapped
    have ok := f.after s hs v hv
    exact (next _ ok).after v.2 rfl z (by rwa [eqn _ ok] at hz')
  · intro s hs
    change ((f.exec.law s).bind _).map _ = _
    apply Eq.trans _ (congrArg (fun law => PMF.bind law g) (f.distribution s hs))
    rw [PMF.bind_map,PMF.map_bind]
    apply bind_congr_support
    intro v hv
    have ok := f.after s hs v hv
    rw [eqn _ ok,PMF.map_comp]
    exact (next _ ok).distribution v.2 rfl
  · intro L s hs live place z hz
    obtain ⟨v,hv,mapped⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨z,hz',rfl⟩ := (PMF.mem_support_map_iff ..).mp mapped
    have ok := f.after s hs v hv
    change s.pc+((lowered t).size+(lowered u).size) ≤ L at place
    have midpc := f.exec.return_pc s hs v hv
    have first := f.time L s hs live (by omega) v hv
    have last := (next _ ok).time L v.2 rfl (f.exec.running s hs live v hv) (by omega) z (by rwa [eqn _ ok] at hz')
    rw [Nat.mul_add]; dsimp only; omega
  · intro L prog s hs live placed place cells width hc hw
    change s.pc+((lowered t).size+(lowered u).size) ≤ L at place
    apply Continues.bind (f.prefix L prog s hs live placed.first (by omega) cells width hc hw)
    intro v hv
    have ok := f.after s hs v hv
    have midpc := f.exec.return_pc s hs v hv
    rw [eqn _ ok]
    exact (next _ ok).prefix L prog v.2 rfl (f.exec.running s hs live v hv)
      (by simpa only [midpc] using placed.second) (by omega) cells width hc hw

def weaken (f : Execution w t m K μ read out) {J} (bound : K ≤ J)
    {post : Memory → Prop} (imp : ∀ v, out v → post v) : Execution w t m J μ read post :=
  { f with
    bounded := fun s hs => (f.bounded s hs).trans bound
    after := fun s hs z hz => imp _ (f.after s hs z hz)
    time := fun L s hs live place z hz => (f.time L s hs live place z hz).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _) }

end Execution
end LinftySVP.Layered.Main.Impl.Prime
