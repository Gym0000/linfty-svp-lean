import LinftySVP.Layered.Impl.Basic.Fuel

/-! # Stopping laws with a potential on the returned memory

`SimP code s K Φ post`: from the live state `s` the fragment stops with a law
whose returns satisfy `post`, and every placed return `z` has
`z.time + U * Φ z.mem ≤ s.time + U * K`. The potential lets a part pay for
itself from credit that is only determined by the memory it returns, as the
terminal loop does with its remaining group credit after a dispatch. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds
open LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Compose Main.Impl.Basic
open private testTime transferTime env_width_pos lowered_whilePos lowered_ifPos
  from LinftySVP.Layered.Impl.Build.Sim

theorem costed_support {β : Type} {k : ℕ} {y : β} {x : β × ℕ}
    (h : x ∈ (Main.Model.costed k y).dist.support) : x = (y,k) := by
  rw [Main.Model.costed, Comp.dist_pay_pure, PMF.mem_support_pure_iff] at h
  exact h

theorem costed_mem {β : Type} (k : ℕ) (y : β) : (y,k) ∈ (Main.Model.costed k y).dist.support := by
  rw [Main.Model.costed, Comp.dist_pay_pure, PMF.mem_support_pure_iff]

theorem stops_pc' {ctl : ℕ} {code : Stmt} {s : State} {law : PMF (ℕ × State)}
    (h : StopsAt ctl code s law) : ∀ z ∈ law.support, z.2.pc = s.pc + code.size := by
  obtain ⟨_,h⟩ := h; exact h.return_pc

theorem stops_running' {ctl : ℕ} {code : Stmt} {s : State} {law : PMF (ℕ × State)}
    (h : StopsAt ctl code s law) : ∀ z ∈ law.support, z.2.halted = false := by
  obtain ⟨_,h⟩ := h; exact h.running

def SimP (ctl U L : ℕ) (e : Envelope) (code : Stmt) (s : State) (K : ℕ) (Φ : Memory → ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ law : PMF (ℕ × State), StopsAt ctl code s law ∧ (∀ z ∈ law.support, post z.2.mem) ∧
    (s.pc + code.size ≤ L → ∀ z ∈ law.support, z.2.time + U * Φ z.2.mem ≤ s.time + U*K) ∧
    ∀ prog, At prog s.pc (fragment ctl code s.pc) → s.pc + code.size ≤ L →
      ∀ cells width, e.cells ≤ cells → e.width ≤ width → Continues prog s law cells width

variable {ctl U L : ℕ} {e : Envelope} {code a b : Stmt} {s : State} {K : ℕ}
  {Φ : Memory → ℕ} {post : Memory → Prop}

theorem SimP.reach (h : SimP ctl U L e code s K Φ post) {law : PMF (ℕ × State)}
    (hl : StopsAt ctl code s law) : ∀ z ∈ law.support, post z.2.mem := by
  obtain ⟨law',st,p,_⟩ := h
  rw [StopsAt.unique st hl] at p
  exact p

theorem SimP.weaken {K' : ℕ} {Φ' : Memory → ℕ} {post' : Memory → Prop}
    (h : SimP ctl U L e code s K Φ post) (hk : K ≤ K') (hΦ : ∀ u, post u → Φ' u ≤ Φ u)
    (hp : ∀ u, post u → post' u) : SimP ctl U L e code s K' Φ' post' := by
  obtain ⟨law,st,p,t,c⟩ := h
  refine ⟨law,st,fun z hz => hp _ (p z hz),fun place z hz => ?_,c⟩
  have := t place z hz
  have a := Nat.mul_le_mul_left U (hΦ _ (p z hz))
  have b := Nat.mul_le_mul_left U hk
  omega

theorem SimP.toSim {β : Type} {K' : ℕ} (h : SimP ctl U L e code s K Φ post) (le : K ≤ K') (y : β) :
    Sim ctl U L e code s (Main.Model.costed K' y) (fun y' u => y' = y ∧ post u) := by
  obtain ⟨law,st,p,t,c⟩ := h
  have fst : (law.map fun z => (z,y)).map Prod.fst = law := by
    rw [PMF.map_comp]; exact PMF.map_id _
  refine ⟨law.map fun z => (z,y),by rw [fst]; exact st,?_,?_,?_,?_⟩
  · rw [PMF.map_comp, Main.Model.costed, Comp.value_pay, Comp.value_pure]
    exact PMF.map_const _ _
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact ⟨rfl,p z hz⟩
  · intro place q hq K'' bound
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have := t place z hz
    have m := Nat.mul_le_mul_left U (le.trans (bound K' (costed_mem K' y)))
    dsimp only
    omega
  · intro prog placed place cells width hc hw
    rw [fst]; exact c prog placed place cells width hc hw

theorem SimP.ofSteps {w : Window} {t : Text} {u : Memory} {k : ℕ}
    (h : Steps w t s.mem u k) (live : s.halted = false) (cost : k + Φ u ≤ K) :
    SimP Main.ctl (w.unit L) L (w.env L) (lowered t) s K Φ (fun v => v = u) := by
  obtain ⟨j,stops,_,hold,time,pre⟩ := Sim.ofSteps (L := L) h s rfl live le_rfl ()
  refine ⟨j.map Prod.fst,stops,?_,?_,pre⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hold p hp).2
  · intro place z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have t := time place p hp k (fun k' hk => by
      have := costed_support hk; simp only [Prod.mk.injEq] at this; omega)
    rw [(hold p hp).2]
    have c := Nat.mul_le_mul_left (w.unit L) cost
    rw [Nat.mul_add] at c
    omega

private theorem choose_laws {ι : Type} {P : ι → Prop} {Q : ι → PMF (ℕ × State) → Prop}
    (d : PMF (ℕ × State))
    (h : ∀ t, P t → ∃ law, Q t law) : ∃ next : ι → PMF (ℕ × State), ∀ t, P t → Q t (next t) := by
  classical
  exact ⟨fun t => if ht : P t then (h t ht).choose else d,
    fun t ht => by simp only [dite_eq_left ht]; exact (h t ht).choose_spec⟩

theorem SimP.seq {Ka : ℕ} {Φa : Memory → ℕ} {mid : Memory → Prop}
    (ha : SimP ctl U L e a s Ka Φa mid)
    (hb : ∀ t : State, t.halted = false → t.pc = s.pc + a.size → mid t.mem →
      ∃ Kb, Ka + Kb ≤ K + Φa t.mem ∧ SimP ctl U L e b t Kb Φ post) :
    SimP ctl U L e (.seq a b) s K Φ post := by
  obtain ⟨la,stopsA,postA,timeA,preA⟩ := ha
  obtain ⟨Bf,stA⟩ := stopsA
  have pcA := stA.return_pc
  obtain ⟨next,spec⟩ := choose_laws (PMF.pure (0,s)) (P := fun t => t.halted = false ∧ t.pc = s.pc + a.size ∧ mid t.mem)
    (Q := fun t law => ∃ Kb, Ka + Kb ≤ K + Φa t.mem ∧ StopsAt ctl b t law ∧
      (∀ z ∈ law.support, post z.2.mem) ∧
      (t.pc + b.size ≤ L → ∀ z ∈ law.support, z.2.time + U * Φ z.2.mem ≤ t.time + U*Kb) ∧
      ∀ prog, At prog t.pc (fragment ctl b t.pc) → t.pc + b.size ≤ L →
        ∀ cells width, e.cells ≤ cells → e.width ≤ width → Continues prog t law cells width)
    (fun t ⟨tl,tpc,tm⟩ => by
      obtain ⟨Kb,le,law,h1,h2,h3,h4⟩ := hb t tl tpc tm
      exact ⟨law,Kb,le,h1,h2,h3,h4⟩)
  have at_ : ∀ x ∈ la.support, x.2.halted = false ∧ x.2.pc = s.pc + a.size ∧ mid x.2.mem :=
    fun x hx => ⟨stA.running x hx,pcA x hx,postA x hx⟩
  refine ⟨la.bind fun x => (next x.2).map fun y => (x.1+y.1,y.2),?_,?_,?_,?_⟩
  · refine StopsAt.seq ⟨Bf,stA⟩ (fun x => next x.2) (fun x hx => ?_)
    obtain ⟨_,_,st,_⟩ := spec _ (at_ x hx)
    exact st
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨_,_,_,pb,_⟩ := spec _ (at_ x hx)
    exact pb y hy
  · intro place z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨Kb,le,_,_,tb,_⟩ := spec _ (at_ x hx)
    change s.pc + (a.size+b.size) ≤ L at place
    have first := timeA (by omega) x hx
    have second := tb (by rw [pcA x hx]; omega) y hy
    have sum := Nat.mul_le_mul_left U le
    rw [Nat.mul_add, Nat.mul_add] at sum
    dsimp only; omega
  · intro prog placed place cells width hc hw
    change s.pc + (a.size+b.size) ≤ L at place
    refine Continues.bind (b := next) (preA prog placed.first (by omega) cells width hc hw) ?_
    intro x hx
    obtain ⟨_,_,_,_,_,cb⟩ := spec _ (at_ x hx)
    exact cb prog (by rw [pcA x hx]; exact placed.second)
      (by rw [pcA x hx]; omega) cells width hc hw

section Control
variable {w : Window} {r : Fin 256} {x z body : Text}

theorem SimP.ifTrue (live : s.halted = false) (pos : 0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width)
    (yes : ∀ t : State, t.mem = s.mem → t.halted = false → t.pc = s.pc + (lowered z).size + 3 →
      SimP Main.ctl (w.unit L) L (w.env L) (lowered x) t K Φ post) :
    SimP Main.ctl (w.unit L) L (w.env L) (lowered (.ifPos r x z)) s (1+K) Φ post := by
  rw [lowered_ifPos]
  let t := testState r.val (s.pc + (lowered z).size + 3) s
  have tpc : t.pc = s.pc + (lowered z).size + 3 := by simp [t,testState_pc,pos]
  obtain ⟨j,stops,hold,time,pre⟩ := yes t (by simp [t]) rfl tpc
  refine ⟨j.map fun q => (1+q.1,q.2),StopsAt.ifTrue live pos stops,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hold q hq
  · intro place p hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    have paid : t.time ≤ s.time + w.unit L := testTime (by omega) (r.isLt.trans reg) word
    have inner := time (by omega) q hq
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only; omega
  · intro prog placed place cells width hc hw
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    obtain ⟨head,_,_,branch⟩ := Returning.if_parts placed
    have inner := pre prog (by rw [tpc]; exact branch) (by omega) cells width hc hw
    have first := one prog s _ cells width head
      (show r.val < cells from (r.isLt.trans reg).trans_le hc)
    exact Continues.prepend (test_run live head) first inner

theorem SimP.whileDone (live : s.halted = false) (neg : ¬0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width) (cost : 3 + Φ (s.mem.update Main.ctl 1) ≤ K) :
    SimP Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) s K Φ
      (fun u => u = s.mem.update Main.ctl 1) :=
  SimP.ofSteps (Steps.whileDone neg reg word) live cost

theorem SimP.whileMore {Kb : ℕ} {Φb : Memory → ℕ} {mid : Memory → Prop}
    (live : s.halted = false) (pos : 0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width)
    (step : SimP Main.ctl (w.unit L) L (w.env L) (lowered body) (Returning.loopTest r.val s) Kb Φb mid)
    (rest : ∀ (t : State) (v : Memory), t.halted = false → t.pc = s.pc → mid v →
      t.mem = v.update Main.ctl 1 → ∃ Kr, 3+Kb+Kr ≤ K+Φb v ∧
        SimP Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) t Kr Φ post) :
    SimP Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) s K Φ post := by
  have tpc : (Returning.loopTest r.val s).pc = s.pc + 3 := by
    simp [Returning.loopTest,testState_pc,pos]
  obtain ⟨lb,stopsB,holdB,timeB,preB⟩ := step
  have pcB := stops_pc' stopsB
  rw [lowered_whilePos] at rest ⊢
  let W := Stmt.whilePos r.val (lowered body)
  let back := fun q : State => Returning.loopReturn Main.ctl s q
  obtain ⟨next,spec⟩ := choose_laws (PMF.pure (0,s)) (P := fun x : ℕ × State => x ∈ lb.support)
    (Q := fun x law => ∃ Kr, 3+Kb+Kr ≤ K+Φb x.2.mem ∧
      StopsAt Main.ctl W (back x.2) law ∧ (∀ z ∈ law.support, post z.2.mem) ∧
      ((back x.2).pc + W.size ≤ L → ∀ z ∈ law.support,
        z.2.time + w.unit L * Φ z.2.mem ≤ (back x.2).time + w.unit L*Kr) ∧
      ∀ prog, At prog (back x.2).pc (fragment Main.ctl W (back x.2).pc) →
        (back x.2).pc + W.size ≤ L →
        ∀ cells width, (w.env L).cells ≤ cells → (w.env L).width ≤ width →
          Continues prog (back x.2) law cells width)
    (fun x hx => by
      obtain ⟨Kr,le,law,h1,h2,h3,h4⟩ := rest (back x.2) x.2.mem rfl (Returning.loopReturn_pc ..)
        (holdB x hx) rfl
      exact ⟨law,Kr,le,h1,h2,h3,h4⟩)
  let law := lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2)
  refine ⟨law,?_,?_,?_,?_⟩
  · refine StopsAt.whileMore live pos ⟨_,stopsB.choose_spec⟩ next (fun x hx => ?_)
    obtain ⟨_,_,st,_⟩ := spec x hx
    exact st
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨_,_,_,pr,_⟩ := spec x hx
    exact pr y hy
  · intro place z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨Kr,le,_,_,tr,_⟩ := spec x hx
    have again : (back x.2).pc + W.size ≤ L := by
      rw [Returning.loopReturn_pc]; exact place
    change s.pc + ((lowered body).size+5) ≤ L at place
    have pc := pcB x hx
    have testCost : (Returning.loopTest r.val s).time ≤ s.time + w.unit L :=
      testTime (by omega) (r.isLt.trans reg) word
    have bodyCost := timeB (by omega) x hx
    have backCost : (back x.2).time ≤ x.2.time + 2 * w.unit L :=
      transferTime (target := s.pc) (by omega) reg
    have restCost := tr again y hy
    have total := Nat.mul_le_mul_left (w.unit L) le
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at total
    dsimp only; omega
  · intro prog placed place cells width hc hw
    have again : ∀ v : State, (back v).pc + W.size ≤ L := fun v => by
      rw [Returning.loopReturn_pc]; exact place
    change s.pc + ((lowered body).size+5) ≤ L at place
    obtain ⟨head,_,branch,edge⟩ := At.whileParts placed
    have inner := preB prog (by rw [tpc]; exact branch) (by omega) cells width hc hw
    have first := one prog s _ cells width head
      (show r.val < cells from (r.isLt.trans reg).trans_le hc)
    have mid : Continues prog (Returning.loopTest r.val s)
        (lb.map fun q => (q.1+2,back q.2)) cells width := by
      have h := Continues.bind (b := fun q => PMF.pure (2,back q)) inner (by
        intro q hq
        have rl := stops_running' ⟨_,stopsB.choose_spec⟩ q hq
        have placed' : At prog q.2.pc [.const Main.ctl 1,.jmpPos Main.ctl s.pc] := by
          rw [pcB q hq,tpc]; exact edge
        exact Continues.pure (run_transfer prog Main.ctl s.pc q.2 rl placed')
          (transfer_prefix prog q.2 Main.ctl s.pc cells width rl placed' (reg.trans_le hc)
            ((env_width_pos w L).trans hw)))
      have e : (lb.bind fun q => (PMF.pure (2,back q.2)).map
          fun y => (q.1+y.1,y.2)) = lb.map fun q => (q.1+2,back q.2) := by
        simp only [PMF.pure_map]; rfl
      rw [e] at h; exact h
    have h := Continues.prepend (test_run live head) first mid
    rw [PMF.map_comp] at h
    have all := Continues.bind_map (b := next) h (fun x hx => by
      obtain ⟨_,_,_,_,_,c⟩ := spec x hx
      exact c prog (by rw [Returning.loopReturn_pc]; exact placed) (again _) cells width hc hw)
    have e : ∀ q : ℕ × State, ((fun z : ℕ × State => (1+z.1,z.2)) ∘
        fun q : ℕ × State => (q.1+2,back q.2)) q = (q.1+3,back q.2) := fun q => by
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
    simp only [e] at all
    exact all

end Control

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
