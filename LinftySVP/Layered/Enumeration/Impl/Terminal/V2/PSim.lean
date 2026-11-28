import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Flex

/-! # Uniform fuel over an indexed family of entries

`PSim w L code Pre K Φ post`: one fuel for every live entry `m` of every
`Pre i`, and there the stopping law of `SimP` with charge `K i`, potential `Φ`
and postcondition `post i m`. The index carries ghost data (a cursor state,
an entry memory); the postcondition may refer to the entry memory. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds
open LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Compose Main.Impl.Basic
open private lowered_whilePos lowered_ifPos from LinftySVP.Layered.Impl.Build.Sim

def PSim (w : Window) (L : ℕ) (code : Stmt) {ι : Type} (Pre : ι → Memory → Prop) (K : ι → ℕ)
    (Φ : Memory → ℕ) (post : ι → Memory → Memory → Prop) : Prop :=
  ∃ B, ∀ i (s : State), Pre i s.mem → s.halted = false →
    SimP Main.ctl (w.unit L) L (w.env L) code s (K i) Φ (post i s.mem) ∧ Within code s B

variable {w : Window} {L : ℕ} {code a b : Stmt} {ι κ : Type} {Pre : ι → Memory → Prop}
  {K : ι → ℕ} {Φ : Memory → ℕ} {post : ι → Memory → Memory → Prop}

theorem SimP.ofSim' {ctl U L : ℕ} {e : Envelope} {s : State} {A K : ℕ} {Φ : Memory → ℕ}
    {post : Memory → Prop}
    (h : Sim ctl U L e code s (Main.Model.costed A ()) (fun _ u => post u))
    (bound : ∀ u, post u → A + Φ u ≤ K) : SimP ctl U L e code s K Φ post := by
  obtain ⟨j,stops,_,hold,time,pre⟩ := h
  refine ⟨j.map Prod.fst,stops,?_,?_,pre⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hold p hp
  · intro place z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have t := time place p hp A (fun k hk => by
      have := costed_support hk; simp only [Prod.mk.injEq] at this; omega)
    have c := Nat.mul_le_mul_left U (bound _ (hold p hp))
    rw [Nat.mul_add] at c
    omega

/-- Reindex, weaken the charge, the potential and the postcondition. -/
theorem PSim.reindex {Pre' : κ → Memory → Prop} {K' : κ → ℕ} {Φ' : Memory → ℕ}
    {post' : κ → Memory → Memory → Prop}
    (h : PSim w L code Pre K Φ post)
    (f : ∀ j m, Pre' j m → ∃ i, Pre i m ∧ K i ≤ K' j ∧
      ∀ u, post i m u → Φ' u ≤ Φ u ∧ post' j m u) :
    PSim w L code Pre' K' Φ' post' := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun j s hs live => ?_⟩
  obtain ⟨i,hi,hk,hp⟩ := f j s.mem hs
  obtain ⟨sim,within⟩ := h i s hi live
  exact ⟨sim.weaken hk (fun u hu => (hp u hu).1) (fun u hu => (hp u hu).2),within⟩

theorem PSim.of_false (h : ∀ i m, ¬Pre i m) : PSim w L code Pre K Φ post :=
  ⟨0,fun i s hs _ => (h i _ hs).elim⟩

theorem PSim.ofPath {t : Text} (c : ℕ)
    (h : ∀ i m, Pre i m → ∃ u k, Steps w t m u k ∧ k ≤ c ∧ k + Φ u ≤ K i ∧ post i m u) :
    PSim w L (lowered t) Pre K Φ post := by
  refine ⟨c,fun i s hs live => ?_⟩
  obtain ⟨u,k,steps,fuel,cost,good⟩ := h i s.mem hs
  refine ⟨?_,(Within.ofSteps steps s rfl live).mono fuel⟩
  exact (SimP.ofSteps (L := L) steps live cost).weaken le_rfl (fun _ _ => le_rfl)
    (fun v hv => hv ▸ good)

/-- An abstract child component with a deterministic counted model. -/
theorem PSim.ofCall {t : Text} {p : Protocol} (comp : Component t p w L) (x : p.In) {kc : ℕ}
    {Y : p.Out} (model : p.model x = Main.Model.costed kc Y)
    (frame : ∀ i m, Pre i m → ∃ F : HProp, holds (p.pre x ∗ F) m ∧
      ∀ u, holds (p.post Y ∗ F) u → post i m u ∧ kc + Φ u ≤ K i) :
    PSim w L (lowered t) Pre K Φ post := by
  refine ⟨comp.certificate.ceiling,fun i s hs live => ?_⟩
  obtain ⟨F,hf,good⟩ := frame i s.mem hs
  have entry : p.entry s.mem := ⟨x,holds_left hf⟩
  refine ⟨?_,Within.ofReturning comp.certificate.exec s entry live (comp.certificate.bounded s entry)⟩
  have sim := Sim.ofRefines comp.refines x s F hf live
  rw [model] at sim
  have mapped := Sim.map (fun _ => ()) sim (post₂ := fun _ u => post i s.mem u ∧ kc + Φ u ≤ K i)
    (fun y u hy hu => by
      rw [Main.Model.costed, Comp.value_pay, Comp.value_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact good u hu)
  rw [Main.Model.costed, Comp.pay_pure_bind] at mapped
  exact (SimP.ofSim' (A := kc) mapped (fun u hu => hu.2)).weaken le_rfl (fun _ _ => le_rfl)
    (fun u hu => hu.1)

theorem PSim.seq {Pb : κ → Memory → Prop} {Ka : ι → ℕ} {Kb : κ → ℕ} {Φa : Memory → ℕ}
    {mid : ι → Memory → Memory → Prop} {postb : κ → Memory → Memory → Prop}
    (ha : PSim w L a Pre Ka Φa mid) (hb : PSim w L b Pb Kb Φ postb)
    (link : ∀ i m v, Pre i m → mid i m v → ∃ j, Pb j v ∧ Ka i + Kb j ≤ K i + Φa v ∧
      ∀ u, postb j v u → post i m u) :
    PSim w L (.seq a b) Pre K Φ post := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨W,hb⟩ := hb
  refine ⟨A+W,fun i s hs live => ?_⟩
  obtain ⟨simA,la,stopsA⟩ := ha i s hs live
  constructor
  · refine SimP.seq simA fun t tl _ ht => ?_
    obtain ⟨j,hj,cost,hp⟩ := link i s.mem t.mem hs ht
    exact ⟨Kb j,cost,((hb j t hj tl).1).weaken le_rfl (fun _ _ => le_rfl) (fun u hu => hp u hu)⟩
  · refine Within.seq stopsA fun x hx => ?_
    obtain ⟨j,hj,_,_⟩ := link i s.mem x.2.mem hs (simA.reach ⟨A,stopsA⟩ x hx)
    exact (hb j x.2 hj (stopsA.running x hx)).2

theorem PSim.ifTrue {r : Fin 256} {x z : Text} (pos : ∀ i m, Pre i m → 0 < m r.val)
    (reg : Main.ctl < w.hi) (word : ∀ i m, Pre i m → bits (m r.val) ≤ (w.env 0).width)
    (yes : PSim w L (lowered x) Pre K Φ post) :
    PSim w L (lowered (.ifPos r x z)) Pre (fun i => 1+K i) Φ post := by
  obtain ⟨B,yes⟩ := yes
  refine ⟨1+B,fun i s hs live => ⟨?_,?_⟩⟩
  · refine SimP.ifTrue (L := L) (z := z) live (pos _ _ hs) reg (word _ _ hs) fun t tm tl _ => ?_
    have := (yes i t (tm ▸ hs) tl).1
    rw [tm] at this
    exact this
  · rw [lowered_ifPos]
    exact Within.ifTrue live (pos _ _ hs) (yes i _ (by simpa using hs) rfl).2

theorem PSim.whileDone {r : Fin 256} {body : Text} (neg : ∀ i m, Pre i m → ¬0 < m r.val)
    (reg : Main.ctl < w.hi) (word : ∀ i m, Pre i m → bits (m r.val) ≤ (w.env 0).width)
    (cost : ∀ i m, Pre i m → 3 + Φ (m.update Main.ctl 1) ≤ K i)
    (good : ∀ i m, Pre i m → post i m (m.update Main.ctl 1)) :
    PSim w L (lowered (.whilePos r body)) Pre K Φ post := by
  refine ⟨3,fun i s hs live => ⟨?_,?_⟩⟩
  · exact (SimP.whileDone (L := L) (body := body) live (neg _ _ hs) reg (word _ _ hs)
      (cost _ _ hs)).weaken le_rfl (fun _ _ => le_rfl) (fun u hu => hu ▸ good _ _ hs)
  · rw [lowered_whilePos]
    exact Within.whileDone live (neg _ _ hs)

theorem PSim.whileMore {r : Fin 256} {body : Text} {Pr : κ → Memory → Prop} {Kb : ι → ℕ}
    {Kr : κ → ℕ} {Φb : Memory → ℕ} {mid : ι → Memory → Memory → Prop}
    {postr : κ → Memory → Memory → Prop}
    (pos : ∀ i m, Pre i m → 0 < m r.val) (reg : Main.ctl < w.hi)
    (word : ∀ i m, Pre i m → bits (m r.val) ≤ (w.env 0).width)
    (step : PSim w L (lowered body) Pre Kb Φb mid)
    (rest : PSim w L (lowered (.whilePos r body)) Pr Kr Φ postr)
    (link : ∀ i m v, Pre i m → mid i m v → ∃ j, Pr j (v.update Main.ctl 1) ∧
      3+Kb i+Kr j ≤ K i+Φb v ∧ ∀ u, postr j (v.update Main.ctl 1) u → post i m u) :
    PSim w L (lowered (.whilePos r body)) Pre K Φ post := by
  obtain ⟨B,step⟩ := step
  obtain ⟨W,rest⟩ := rest
  refine ⟨B+3+W,fun i s hs live => ?_⟩
  have tmem : (Returning.loopTest r.val s).mem = s.mem := by simp [Returning.loopTest]
  have st := step i (Returning.loopTest r.val s) (by rw [tmem]; exact hs) rfl
  rw [tmem] at st
  constructor
  · refine SimP.whileMore (L := L) live (pos _ _ hs) reg (word _ _ hs) st.1 ?_
    intro t v tl _ hv tm
    obtain ⟨j,hj,cost,hp⟩ := link i s.mem v hs hv
    have h := (rest j t (tm ▸ hj) tl).1
    rw [tm] at h
    exact ⟨Kr j,cost,h.weaken le_rfl (fun _ _ => le_rfl) (fun u hu => hp u hu)⟩
  · obtain ⟨lb,stops⟩ := st.2
    rw [lowered_whilePos]
    refine Within.whileMore live (pos _ _ hs) stops ?_
    intro x hx
    obtain ⟨j,hj,_,_⟩ := link i s.mem x.2.mem hs (st.1.reach ⟨B,stops⟩ x hx)
    have h := (rest j (Returning.loopReturn Main.ctl s x.2) hj rfl).2
    rwa [lowered_whilePos] at h

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
