import LinftySVP.Layered.Impl.Build.Sim

/-! A pointwise refinement together with an explicit stopping fuel. The
`Sim` half gives the law, time and prefix contracts; the second half is an
actual stopping law within a fixed number of instructions, so that a family
of such judgments at every represented entry yields a uniform `Halts`
witness for the canonical certificate. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Calls
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit Compose

variable {ctl r : ℕ} {code a b body : Stmt} {s : State}

/-! ### Stopping laws with explicit fuel -/

theorem StopsWithin.seqTight {la : PMF (ℕ × State)} {A W : ℕ}
    (ha : StopsWithin ctl a s la A) (next : ℕ × State → PMF (ℕ × State))
    (hb : ∀ x ∈ la.support, StopsWithin ctl b x.2 (next x) W) :
    StopsWithin ctl (.seq a b) s (la.bind fun x => (next x).map fun y => (x.1+y.1,y.2)) (A+W) :=
  Compose.StopsWithin.seqWithFuel ha next hb

theorem StopsWithin.whileMoreTight {lb : PMF (ℕ × State)} {B W : ℕ}
    (live : s.halted = false) (pos : 0 < s.mem r)
    (hb : StopsWithin ctl body (Returning.loopTest r s) lb B) (next : ℕ × State → PMF (ℕ × State))
    (hw : ∀ x ∈ lb.support, StopsWithin ctl (.whilePos r body) (Returning.loopReturn ctl s x.2) (next x) W) :
    StopsWithin ctl (.whilePos r body) s
      (lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2)) (B+3+W) :=
  Compose.StopsWithin.whileMoreWithFuel live pos hb next hw

theorem StopsWithin.ifTrueTight {la : PMF (ℕ × State)} {B : ℕ} (live : s.halted = false)
    (pos : 0 < s.mem r) (h : StopsWithin ctl a (testState r (s.pc+b.size+3) s) la B) :
    StopsWithin ctl (.ifPos r a b) s (la.map fun z => (1+z.1,z.2)) (1+B) :=
  Compose.StopsWithin.ifTrueWithFuel live pos h

theorem StopsWithin.ifFalseTight {lb : PMF (ℕ × State)} {B : ℕ} (live : s.halted = false)
    (neg : ¬0 < s.mem r) (h : StopsWithin ctl b (testState r (s.pc+b.size+3) s) lb B) :
    StopsWithin ctl (.ifPos r a b) s
      (lb.map fun z => (3+z.1,transfer ctl (s.pc+b.size+3+a.size) z.2)) (3+B) :=
  Compose.StopsWithin.ifFalseWithFuel live neg h

/-- A deterministic path stops exactly after its own instruction count. -/
theorem Steps.stops {w : Window} {t : Text} {m u : Memory} {k : ℕ} (h : Steps w t m u k)
    (s : State) (hs : s.mem = m) (live : s.halted = false) :
    ∃ z : State, z.mem = u ∧ StopsWithin Main.ctl (lowered t) s (PMF.pure (k,z)) k := by
  obtain ⟨z,zmem,zpc,zlive,span⟩ := h s hs
  refine ⟨z,zmem,live,?_,?_,?_,?_⟩
  · intro q hq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
    exact le_rfl
  · intro q hq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
    exact zpc
  · intro q hq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
    exact zlive live
  · intro P fuel placed enough
    rw [show fuel = k + (fuel - k) from (Nat.add_sub_of_le enough).symm,run_add,
      (span P live placed _ le_rfl).run,PMF.pure_bind,PMF.pure_bind,Nat.add_sub_cancel_left]

/-! ### The combined judgment -/

/-- A refinement at one live state together with a stopping law within `K`. -/
def Run (w : Window) (L : ℕ) (code : Stmt) (s : State) {β : Type} (m : Comp β)
    (post : β → Memory → Prop) (K : ℕ) : Prop :=
  Sim Main.ctl (w.unit L) L (w.env L) code s m post ∧ ∃ law, StopsWithin Main.ctl code s law K

variable {w : Window} {L : ℕ} {β γ : Type} {m m' : Comp β} {post post' : β → Memory → Prop}

theorem Run.mono {K K' : ℕ} (h : Run w L code s m post K) (le : K ≤ K') : Run w L code s m post K' :=
  ⟨h.1, by obtain ⟨law,hl⟩ := h.2; exact ⟨law,hl.mono le⟩⟩

theorem Run.weaken {K : ℕ} (h : Run w L code s m post K) (value : m.value = m'.value)
    (larger : ∀ y k, (y,k) ∈ m.dist.support → ∃ j, (y,j) ∈ m'.dist.support ∧ k ≤ j)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post' y u) : Run w L code s m' post' K :=
  ⟨h.1.weaken value larger hpost, h.2⟩

theorem Run.congr {K : ℕ} (h : Run w L code s m post K) (eqn : m = m')
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post' y u) : Run w L code s m' post' K := by
  subst eqn
  exact h.weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) hpost

/-- The marginal of a refinement law is the unique stopping law. -/
private theorem joint_point {K : ℕ} {m : Comp β} {post : β → Memory → Prop}
    (h : Run w L code s m post K) {law : PMF (ℕ × State)} (hl : StopsWithin Main.ctl code s law K)
    (x : ℕ × State) (hx : x ∈ law.support) :
    ∃ y, y ∈ m.value.support ∧ post y x.2.mem := by
  obtain ⟨joint,stops,val,hold,_,_⟩ := h.1
  rw [StopsAt.unique ⟨K,hl⟩ stops] at hx
  obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  refine ⟨p.2,?_,hold p hp⟩
  rw [← val]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩

theorem Run.bind {f : β → Comp γ} {post₂ : γ → Memory → Prop} {Ka Kb : ℕ}
    (ha : Run w L a s m post Ka)
    (hb : ∀ y (t : State), y ∈ m.value.support → t.halted = false → t.pc = s.pc + a.size →
      post y t.mem → Run w L b t (f y) post₂ Kb) :
    Run w L (.seq a b) s (m.bind f) post₂ (Ka+Kb) := by
  classical
  refine ⟨ha.1.bind (fun y t hy hl hpc hp => (hb y t hy hl hpc hp).1),?_⟩
  obtain ⟨la,hla⟩ := ha.2
  have each : ∀ x ∈ la.support, ∃ lb, StopsWithin Main.ctl b x.2 lb Kb := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := joint_point ha hla x hx
    exact (hb y x.2 hy (hla.running x hx) (hla.return_pc x hx) hp).2
  let next : ℕ × State → PMF (ℕ × State) := fun x =>
    if hx : x ∈ la.support then (each x hx).choose else PMF.pure x
  refine ⟨_,StopsWithin.seqTight hla next (fun x hx => ?_)⟩
  simp only [next,dite_eq_left hx]
  exact (each x hx).choose_spec

theorem Run.ofSteps {t : Text} {mem u : Memory} {k c : ℕ}
    (h : Steps w t mem u k) (s : State) (hs : s.mem = mem) (live : s.halted = false)
    (hk : k ≤ c) (y : β) :
    Run w L (lowered t) s (Comp.pay c (Comp.pure y)) (fun y' v => y' = y ∧ v = u) k := by
  refine ⟨Sim.ofSteps h s hs live hk y,?_⟩
  obtain ⟨z,_,hz⟩ := Steps.stops h s hs live
  exact ⟨_,hz⟩

/-- A deterministic path whose memory output satisfies `post`. -/
theorem Run.path {t : Text} {mem u : Memory} {k c : ℕ}
    (h : Steps w t mem u k) (s : State) (hs : s.mem = mem) (live : s.halted = false)
    (hk : k ≤ c) (y : β) {post : Memory → Prop} (out : post u) :
    Run w L (lowered t) s (Comp.pay c (Comp.pure y)) (fun y' v => y' = y ∧ post v) k :=
  (Run.ofSteps h s hs live hk y).weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩)
    (fun _ _ _ hv => ⟨hv.1,hv.2 ▸ out⟩)

/-- One use of an actual component, at a framed entry of its protocol. -/
theorem Run.ofComponent {t : Text} {p : Protocol} (c : Component t p w L) (x : p.In) (s : State)
    (F : HProp) (hs : holds (p.pre x ∗ F) s.mem) (live : s.halted = false) :
    Run w L (lowered t) s (p.model x) (fun y u => holds (p.post y ∗ F) u) c.certificate.ceiling := by
  refine ⟨Sim.ofRefines c.refines x s F hs live,?_⟩
  have entry : p.entry s.mem := ⟨x,holds_left hs⟩
  exact ⟨_,(StopsWithin.ofReturning c.certificate.exec s entry live).mono
    (c.certificate.bounded s entry)⟩

/-- A component's law with a separately established stopping fuel. -/
theorem Run.ofComponentWith {t : Text} {p : Protocol} (c : Component t p w L) (x : p.In) (s : State)
    (F : HProp) (hs : holds (p.pre x ∗ F) s.mem) (live : s.halted = false) {K : ℕ}
    (fin : ∃ law, StopsWithin Main.ctl (lowered t) s law K) :
    Run w L (lowered t) s (p.model x) (fun y u => holds (p.post y ∗ F) u) K :=
  ⟨Sim.ofRefines c.refines x s F hs live,fin⟩

theorem Run.skip (s : State) (live : s.halted = false) (y : β) :
    Run w L (lowered (.skip : Text)) s (Comp.pay 0 (Comp.pure y)) (fun y' v => y' = y ∧ v = s.mem) 0 :=
  Run.ofSteps (Steps.skip w s.mem) s rfl live le_rfl y

section Control
variable {rg : Fin 256} {x z bd : Text}

private theorem lowered_whilePos (r : Fin 256) (body : Text) :
    lowered (.whilePos r body) = Stmt.whilePos r.val (lowered body) := by
  change Stmt.whilePos (bank.address 0 r) (lowered body) = _
  rw [show bank.address 0 r = r.val from Nat.zero_add _]

theorem Run.whileDone (live : s.halted = false) (neg : ¬0 < s.mem rg.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem rg.val) ≤ (w.env 0).width) (y : β) :
    Run w L (lowered (.whilePos rg bd)) s (Comp.pay 3 (Comp.pure y))
      (fun y' u => y' = y ∧ u = s.mem.update Main.ctl 1) 3 :=
  Run.ofSteps (Steps.whileDone neg reg word) s rfl live le_rfl y

theorem Run.whileMore {mb : Comp γ} {f : γ → Comp β} {mid : γ → Memory → Prop} {Kb Kr : ℕ}
    (live : s.halted = false) (pos : 0 < s.mem rg.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem rg.val) ≤ (w.env 0).width)
    (step : ∀ t : State, t.mem = s.mem → t.halted = false → t.pc = s.pc + 3 →
      Run w L (lowered bd) t mb mid Kb)
    (rest : ∀ y (t : State), y ∈ mb.value.support → t.halted = false → t.pc = s.pc →
      (∃ v, mid y v ∧ t.mem = v.update Main.ctl 1) →
      Run w L (lowered (.whilePos rg bd)) t (f y) post Kr) :
    Run w L (lowered (.whilePos rg bd)) s (Comp.pay 3 (mb.bind f)) post (Kb+3+Kr) := by
  classical
  refine ⟨Sim.whileMore live pos reg word (fun t hm hl hpc => (step t hm hl hpc).1)
    (fun y t hy hl hpc hv => (rest y t hy hl hpc hv).1),?_⟩
  let t₀ := Returning.loopTest rg.val s
  have hstep := step t₀ rfl rfl (by simp [t₀,Returning.loopTest,testState_pc,pos])
  obtain ⟨lb,hlb⟩ := hstep.2
  have each : ∀ x ∈ lb.support, ∃ lr, StopsWithin Main.ctl (lowered (.whilePos rg bd))
      (Returning.loopReturn Main.ctl s x.2) lr Kr := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := joint_point hstep hlb x hx
    exact (rest y _ hy rfl (Returning.loopReturn_pc ..) ⟨_,hp,rfl⟩).2
  let next : ℕ × State → PMF (ℕ × State) := fun x =>
    if hx : x ∈ lb.support then (each x hx).choose else PMF.pure x
  have tight := StopsWithin.whileMoreTight (body := lowered bd) live pos hlb next (fun x hx => by
    simp only [next,dite_eq_left hx]
    simpa only [lowered_whilePos] using (each x hx).choose_spec)
  rw [← lowered_whilePos] at tight
  exact ⟨_,tight⟩

end Control

/-! ### Uniform halting from pointwise judgments -/

end LinftySVP.Layered.Main.Impl.Calls
