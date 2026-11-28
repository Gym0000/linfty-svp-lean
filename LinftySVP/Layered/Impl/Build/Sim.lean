import LinftySVP.Layered.Impl.Build.Stops

/-! A pointwise refinement calculus for composite texts. The judgment couples
the stopping law from one live state with a counted model computation. Child
contracts enter through `ofRefines`, deterministic paths through `ofSteps`,
and a termination witness turns the family into a `Refines` contract. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit

/-- From the live state `s` the fragment stops with a law jointly distributed
with a value of the model. Time is conditioned on the model value, and every
finite prefix of the placed execution stays inside the envelope. -/
def Sim (ctl U L : ℕ) (e : Envelope) (code : Stmt) (s : State) {β : Type} (m : Comp β)
    (post : β → Memory → Prop) : Prop :=
  ∃ joint : PMF ((ℕ × State) × β),
    StopsAt ctl code s (joint.map Prod.fst) ∧
    joint.map Prod.snd = m.value ∧
    (∀ p ∈ joint.support, post p.2 p.1.2.mem) ∧
    (s.pc + code.size ≤ L → ∀ p ∈ joint.support, ∀ K,
      (∀ k, (p.2,k) ∈ m.dist.support → k ≤ K) → p.1.2.time ≤ s.time + U*K) ∧
    ∀ prog, At prog s.pc (fragment ctl code s.pc) → s.pc + code.size ≤ L →
      ∀ cells width, e.cells ≤ cells → e.width ≤ width →
        Continues prog s (joint.map Prod.fst) cells width

variable {ctl U L : ℕ} {e : Envelope} {code a b : Stmt} {s : State} {β γ : Type}
  {m m' : Comp β} {post post' : β → Memory → Prop}

/-! Local probability, cost and prefix bookkeeping. -/

private theorem map_on_support {ι τ : Type*} (d : PMF ι) {f g : ι → τ}
    (eqn : ∀ x ∈ d.support, f x = g x) : d.map f = d.map g :=
  bind_congr_support d _ _ fun x hx => congrArg PMF.pure (eqn x hx)

private theorem mem_fst {ι τ : Type*} {j : PMF (ι × τ)} {p : ι × τ} (hp : p ∈ j.support) :
    p.1 ∈ (j.map Prod.fst).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩

private theorem mem_snd {ι τ : Type*} {j : PMF (ι × τ)} {p : ι × τ} (hp : p ∈ j.support) :
    p.2 ∈ (j.map Prod.snd).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩

private theorem pay_budget {c : Comp β} {y : β} {n K : ℕ} (hy : y ∈ c.value.support)
    (bound : ∀ k, (y,k) ∈ (Comp.pay n c).dist.support → k ≤ K) :
    n ≤ K ∧ ∀ k, (y,k) ∈ c.dist.support → k ≤ K-n := by
  have full k (hk : (y,k) ∈ c.dist.support) : n+k ≤ K :=
    bound (n+k) ((PMF.mem_support_bind_iff _ _ _).mpr ⟨((),n), (PMF.mem_support_pure_iff _ _).mpr rfl,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(y,k),hk,rfl⟩⟩)
  obtain ⟨⟨y,k⟩,hk,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact ⟨by have := full k hk; omega,fun j hj => by have := full j hj; omega⟩

private theorem pay_total (u : ℕ) {n K : ℕ} (h : n ≤ K) : u*(K-n) + n*u = u*K := by
  rw [Nat.mul_comm n u,← Nat.mul_add,Nat.sub_add_cancel h]

private theorem stops_pc {law : PMF (ℕ × State)} (h : StopsAt ctl code s law) :
    ∀ z ∈ law.support, z.2.pc = s.pc + code.size := by
  obtain ⟨_,h⟩ := h
  exact h.return_pc

private theorem stops_running {law : PMF (ℕ × State)} (h : StopsAt ctl code s law) :
    ∀ z ∈ law.support, z.2.halted = false := by
  obtain ⟨_,h⟩ := h
  exact h.running

/-- A choice of witnesses on a nonempty index set. -/
private theorem choose_on {ι : Type*} {τ : Type*} {S : Set ι} {R : ι → τ → Prop} (ne : S.Nonempty)
    (h : ∀ i ∈ S, ∃ j, R i j) : ∃ f : ι → τ, ∀ i ∈ S, R i (f i) := by
  classical
  obtain ⟨i₀,h₀⟩ := ne
  obtain ⟨j₀,_⟩ := h i₀ h₀
  refine ⟨fun i => if hi : i ∈ S then (h i hi).choose else j₀, fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact (h i hi).choose_spec

/-- Joint laws of a supported family of contracts. -/
private theorem choose_sim {ι δ : Type} {S : Set ι} (ne : S.Nonempty) {st : ι → State}
    {g : ι → Comp δ} {post₂ : δ → Memory → Prop}
    (h : ∀ i ∈ S, Sim ctl U L e code (st i) (g i) post₂) :
    ∃ jb : ι → PMF ((ℕ × State) × δ), ∀ i ∈ S,
      StopsAt ctl code (st i) ((jb i).map Prod.fst) ∧
      (jb i).map Prod.snd = (g i).value ∧
      (∀ p ∈ (jb i).support, post₂ p.2 p.1.2.mem) ∧
      ((st i).pc + code.size ≤ L → ∀ p ∈ (jb i).support, ∀ K,
        (∀ k, (p.2,k) ∈ (g i).dist.support → k ≤ K) → p.1.2.time ≤ (st i).time + U*K) ∧
      ∀ prog, At prog (st i).pc (fragment ctl code (st i).pc) → (st i).pc + code.size ≤ L →
        ∀ cells width, e.cells ≤ cells → e.width ≤ width →
          Continues prog (st i) ((jb i).map Prod.fst) cells width := by
  exact choose_on ne h

/-- The stopping law of a continuation depends only on the returned state. -/
private theorem exists_next {δ : Type} {ja : PMF ((ℕ × State) × β)}
    {jb : (ℕ × State) × β → PMF ((ℕ × State) × δ)} {st : ℕ × State → State}
    (h : ∀ p ∈ ja.support, StopsAt ctl code (st p.1) ((jb p).map Prod.fst)) :
    ∃ next : ℕ × State → PMF (ℕ × State),
      (∀ p ∈ ja.support, (jb p).map Prod.fst = next p.1) ∧
      ∀ x ∈ (ja.map Prod.fst).support, StopsAt ctl code (st x) (next x) := by
  classical
  let next : ℕ × State → PMF (ℕ × State) := fun x =>
    if hx : ∃ y, (x,y) ∈ ja.support then (jb (x,hx.choose)).map Prod.fst else PMF.pure x
  have eqn : ∀ p ∈ ja.support, (jb p).map Prod.fst = next p.1 := by
    intro p hp
    have hx : ∃ y, (p.1,y) ∈ ja.support := ⟨p.2,hp⟩
    simp only [next,dite_eq_left hx]
    exact StopsAt.unique (h p hp) (h (p.1,hx.choose) hx.choose_spec)
  refine ⟨next,eqn,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  rw [← eqn p hp]
  exact h p hp

private theorem continues_after {ι : Type*} {P : Program} {s t : State} {n cells width : ℕ}
    {d : PMF ι} {f : ι → ℕ × State} (he : run P n s = PMF.pure t)
    (hb : PrefixBounds P s n cells width) (ht : Continues P t (d.map f) cells width) :
    Continues P s (d.map fun x => (n+(f x).1,(f x).2)) cells width := by
  have h := Continues.prepend he hb ht
  rw [PMF.map_comp] at h
  exact h

private theorem continues_then {ι : Type*} {P : Program} {s : State} {n cells width : ℕ}
    {d : PMF ι} {f : ι → ℕ × State} {g : ι → State} (ha : Continues P s (d.map f) cells width)
    (hb : ∀ x ∈ d.support, run P n (f x).2 = PMF.pure (g x) ∧
      PrefixBounds P (f x).2 n cells width) :
    Continues P s (d.map fun x => ((f x).1+n,g x)) cells width := by
  have h := Continues.bind_map (b := fun x => PMF.pure (n,g x)) ha
    (fun x hx => Continues.pure (hb x hx).1 (hb x hx).2)
  simp only [PMF.pure_map] at h
  exact h

private theorem lowered_ifPos (r : Fin 256) (x z : Text) :
    lowered (.ifPos r x z) = Stmt.ifPos r.val (lowered x) (lowered z) := by
  change Stmt.ifPos (bank.address 0 r) (lowered x) (lowered z) = _
  rw [show bank.address 0 r = r.val from Nat.zero_add _]

private theorem lowered_whilePos (r : Fin 256) (body : Text) :
    lowered (.whilePos r body) = Stmt.whilePos r.val (lowered body) := by
  change Stmt.whilePos (bank.address 0 r) (lowered body) = _
  rw [show bank.address 0 r = r.val from Nat.zero_add _]

private theorem testTime {w : Window} {L : ℕ} {s : State} {r target : ℕ}
    (targetBound : target ≤ L) (reg : r < w.hi) (word : bits (s.mem r) ≤ (w.env 0).width) :
    (testState r target s).time ≤ s.time + w.unit L := by
  have a := (Nat.size_le.mp (le_refl (addressBits (max w.hi L))))
  change max w.hi L < 2^addressBits (max w.hi L) at a
  have fits : FitsPrice (addressBits (max w.hi L)) (w.env L).width s.mem (.jmpPos r target) := by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro
      (And.intro ((reg.le.trans (le_max_left ..)).trans_lt a) ((targetBound.trans (le_max_right ..)).trans_lt a))
      (word.trans (width_mono w L))
  exact Nat.add_le_add_left (cost_le_price fits) s.time

private theorem transferTime {w : Window} {L : ℕ} {s : State} {target : ℕ}
    (targetBound : target ≤ L) (reg : Main.ctl < w.hi) :
    (transfer Main.ctl target s).time ≤ s.time + 2 * w.unit L := by
  have hw : 1 ≤ (w.env L).width := by simp [Window.env]
  have addr := (reg.trans_le (address_bound w.hi L))
  have oneWord : bits (1:ℤ) ≤ (w.env L).width := hw
  have ta : target < 2^addressBits (max w.hi L) :=
    targetBound.trans_lt ((le_max_right w.hi L).trans_lt (Nat.size_le.mp (le_refl _)))
  have first := @cost_le_price (addressBits (max w.hi L)) (w.env L).width s.mem (.const Main.ctl 1) (by
    simpa [FitsPrice,pricedAddresses,memoryAddresses,operands] using And.intro addr oneWord)
  have second := @cost_le_price (addressBits (max w.hi L)) (w.env L).width (s.mem.update Main.ctl 1)
    (.jmpPos Main.ctl target) (by
      simpa [FitsPrice,pricedAddresses,operands] using And.intro (And.intro addr ta) oneWord)
  change s.time + instructionCost s.mem (.const Main.ctl 1) +
    instructionCost (s.mem.update Main.ctl 1) (.jmpPos Main.ctl target) ≤ _
  unfold Window.unit; omega

private theorem env_width_pos (w : Window) (L : ℕ) : 1 ≤ (w.env L).width := by simp [Window.env]

/-- A contract of any certificate of this text, used at one framed entry. -/
theorem Sim.ofRefines {α : Type} {p : Memory → Prop} {c : Returning ctl code p} {P : α → HProp}
    {Q : β → HProp} {dm : Memory → β} {f : α → Comp β}
    (h : Refines c P Q dm f U L e) (x : α) (s : State) (F : HProp)
    (hs : holds (P x ∗ F) s.mem) (live : s.halted = false) :
    Sim ctl U L e code s (f x) (fun y u => holds (Q y ∗ F) u) := by
  have fst : ((c.law s).map fun z => (z,dm z.2.mem)).map Prod.fst = c.law s := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  unfold Sim
  refine ⟨(c.law s).map fun z => (z,dm z.2.mem),?_,?_,?_,?_,?_⟩
  · rw [fst]
    exact StopsAt.ofReturning c s (h.valid x _ (holds_left hs)) live
  · rw [PMF.map_comp]
    exact h.distribution x s F hs
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact h.represents x s F hs z hz
  · intro place q hq K bound
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact h.time x s F hs live place z hz K bound
  · intro prog placed place cells width hc hw
    rw [fst]
    exact h.prefix x prog s F hs live placed place cells width hc hw

theorem Sim.bind {f : β → Comp γ} {post₂ : γ → Memory → Prop}
    (ha : Sim ctl U L e a s m post)
    (hb : ∀ y (t : State), y ∈ m.value.support → t.halted = false → t.pc = s.pc + a.size →
      post y t.mem → Sim ctl U L e b t (f y) post₂) :
    Sim ctl U L e (.seq a b) s (m.bind f) post₂ := by
  obtain ⟨ja,stopsA,valA,postA,timeA,preA⟩ := ha
  have inA : ∀ p ∈ ja.support, p.2 ∈ m.value.support := fun p hp => by
    rw [← valA]; exact mem_snd hp
  have pcA := stops_pc stopsA
  have sub : ∀ p ∈ ja.support, Sim ctl U L e b p.1.2 (f p.2) post₂ := fun p hp =>
    hb p.2 p.1.2 (inA p hp) (stops_running stopsA _ (mem_fst hp)) (pcA _ (mem_fst hp)) (postA p hp)
  obtain ⟨jb,hjb⟩ := choose_sim ja.support_nonempty (st := fun p => p.1.2) (g := fun p => f p.2) sub
  obtain ⟨next,eqn,stopsB⟩ := exists_next (st := Prod.snd) (fun p hp => (hjb p hp).1)
  have fst : (ja.bind fun p => (jb p).map fun q => ((p.1.1+q.1.1,q.1.2),q.2)).map Prod.fst =
      ja.bind fun p => ((jb p).map Prod.fst).map fun y => (p.1.1+y.1,y.2) := by
    simp only [PMF.map_bind,PMF.map_comp]
    rfl
  unfold Sim
  refine ⟨ja.bind fun p => (jb p).map fun q => ((p.1.1+q.1.1,q.1.2),q.2),?_,?_,?_,?_,?_⟩
  · have law : (ja.bind fun p => ((jb p).map Prod.fst).map fun y => (p.1.1+y.1,y.2)) =
        (ja.map Prod.fst).bind fun x => (next x).map fun y => (x.1+y.1,y.2) := by
      rw [PMF.bind_map]
      apply bind_congr_support
      intro p hp
      change ((jb p).map Prod.fst).map _ = (next p.1).map _
      rw [eqn p hp]
    rw [fst,law]
    exact StopsAt.seq stopsA next stopsB
  · rw [PMF.map_bind,Comp.value_bind,← valA,PMF.bind_map]
    apply bind_congr_support
    intro p hp
    rw [PMF.map_comp]
    exact (hjb p hp).2.1
  · intro p hp
    obtain ⟨u,hu,mapped⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mapped
    exact (hjb u hu).2.2.1 q hq
  · intro place p hp K bound
    obtain ⟨u,hu,mapped⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mapped
    change s.pc + (a.size+b.size) ≤ L at place
    have final : q.2 ∈ (f u.2).value.support := by
      rw [← (hjb u hu).2.1]; exact mem_snd hq
    obtain ⟨i,j,bi,bj,ij⟩ := Comp.bind_output_costs m f (inA u hu) final bound
    have pc := pcA _ (mem_fst hu)
    have first := timeA (by omega) u hu i bi
    have second := (hjb u hu).2.2.2.1 (by omega) q hq j bj
    have sum := Nat.mul_le_mul_left U ij
    rw [Nat.mul_add] at sum
    dsimp only; omega
  · intro prog placed place cells width hc hw
    change s.pc + (a.size+b.size) ≤ L at place
    rw [fst]
    refine Continues.bind_map (b := fun p => (jb p).map Prod.fst)
      (preA prog placed.first (by omega) cells width hc hw) ?_
    intro p hp
    have pc := pcA _ (mem_fst hp)
    exact (hjb p hp).2.2.2.2 prog (by rw [pc]; exact placed.second) (by omega) cells width hc hw

/-- Larger model counts on each output fibre, and a weaker postcondition. -/
theorem Sim.weaken (h : Sim ctl U L e code s m post) (value : m.value = m'.value)
    (larger : ∀ y k, (y,k) ∈ m.dist.support → ∃ j, (y,j) ∈ m'.dist.support ∧ k ≤ j)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post' y u) :
    Sim ctl U L e code s m' post' := by
  obtain ⟨j,stops,val,hold,time,pre⟩ := h
  refine ⟨j,stops,val.trans value,?_,?_,pre⟩
  · intro p hp
    exact hpost _ _ (by rw [← val]; exact mem_snd hp) (hold p hp)
  · intro place p hp K bound
    apply time place p hp K
    intro k hk
    obtain ⟨i,hi,le⟩ := larger _ k hk
    exact le.trans (bound i hi)

theorem Sim.map {post₂ : γ → Memory → Prop} (g : β → γ) (h : Sim ctl U L e code s m post)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post₂ (g y) u) :
    Sim ctl U L e code s (m.bind fun y => Comp.pure (g y)) post₂ := by
  obtain ⟨j,stops,val,hold,time,pre⟩ := h
  have fst : (j.map fun p => (p.1,g p.2)).map Prod.fst = j.map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  unfold Sim
  refine ⟨j.map fun p => (p.1,g p.2),?_,?_,?_,?_,?_⟩
  · rw [fst]
    exact stops
  · rw [PMF.map_comp,Comp.value_bind,← val,PMF.bind_map]
    simp only [Comp.value_pure]
    rfl
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hpost _ _ (by rw [← val]; exact mem_snd hq) (hold q hq)
  · intro place p hp K bound
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    apply time place q hq K
    intro k hk
    exact bound k ((PMF.mem_support_bind_iff _ _ _).mpr ⟨(q.2,k),hk,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(g q.2,0),(PMF.mem_support_pure_iff _ _).mpr rfl,rfl⟩⟩)
  · intro prog placed place cells width hc hw
    rw [fst]
    exact pre prog placed place cells width hc hw

/-- A deterministic path of fixed text, charged at most `c` model operations. -/
theorem Sim.ofSteps {w : Window} {t : Text} {mem u : Memory} {k c : ℕ}
    (h : Steps w t mem u k) (s : State) (hs : s.mem = mem) (live : s.halted = false)
    (hk : k ≤ c) (y : β) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered t) s (Comp.pay c (Comp.pure y))
      (fun y' v => y' = y ∧ v = u) := by
  obtain ⟨z,zmem,zpc,zlive,span⟩ := h s hs
  unfold Sim
  refine ⟨PMF.pure ((k,z),y),?_,?_,?_,?_,?_⟩
  · rw [PMF.pure_map]
    refine ⟨k,live,?_,?_,?_,?_⟩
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
  · rw [PMF.pure_map,Comp.value_pay,Comp.value_pure]
  · intro p hp
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    exact ⟨rfl,zmem⟩
  · intro place p hp K bound
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    let prog := List.replicate s.pc (.halt : Instr) ++ fragment Main.ctl (lowered t) s.pc
    have placed : At prog s.pc (fragment Main.ctl (lowered t) s.pc) := by
      simpa [prog] using (At.self prog).right
    exact (span prog live placed L place).time.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hk.trans (bound c (by simp)))) _)
  · intro prog placed place cells width hc hw
    rw [PMF.pure_map]
    have path := span prog live placed L place
    exact Continues.pure path.run (path.prefix.mono hc hw)

section Control
variable {w : Window} {r : Fin 256} {x z body : Text}

theorem Sim.ifTrue (live : s.halted = false) (pos : 0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width)
    (yes : ∀ t : State, t.mem = s.mem → t.halted = false → t.pc = s.pc + (lowered z).size + 3 →
      Sim Main.ctl (w.unit L) L (w.env L) (lowered x) t m post) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered (.ifPos r x z)) s (Comp.pay 1 m) post := by
  rw [lowered_ifPos]
  let t := testState r.val (s.pc + (lowered z).size + 3) s
  have tpc : t.pc = s.pc + (lowered z).size + 3 := by simp [t,testState_pc,pos]
  obtain ⟨j,stops,val,hold,time,pre⟩ := yes t rfl rfl tpc
  have fst : (j.map fun p => ((1+p.1.1,p.1.2),p.2)).map Prod.fst =
      (j.map Prod.fst).map fun q => (1+q.1,q.2) := by
    rw [PMF.map_comp,PMF.map_comp]
    rfl
  unfold Sim
  refine ⟨j.map fun p => ((1+p.1.1,p.1.2),p.2),?_,?_,?_,?_,?_⟩
  · rw [fst]
    exact StopsAt.ifTrue live pos stops
  · rw [PMF.map_comp,Comp.value_pay]
    exact val
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hold q hq
  · intro place p hp K bound
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    have supported : q.2 ∈ m.value.support := by rw [← val]; exact mem_snd hq
    obtain ⟨enough,budget⟩ := pay_budget supported bound
    have paid : t.time ≤ s.time + w.unit L := testTime (by omega) (r.isLt.trans reg) word
    have inner := time (by omega) q hq _ budget
    have total := pay_total (w.unit L) enough
    dsimp only; omega
  · intro prog placed place cells width hc hw
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    obtain ⟨head,_,_,branch⟩ := Returning.if_parts placed
    have inner := pre prog (by rw [tpc]; exact branch) (by omega) cells width hc hw
    have first := one prog s _ cells width head
      (show r.val < cells from (r.isLt.trans reg).trans_le hc)
    rw [PMF.map_comp]
    exact continues_after (test_run live head) first inner

theorem Sim.ifFalse (live : s.halted = false) (neg : ¬0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width)
    (no : ∀ t : State, t.mem = s.mem → t.halted = false → t.pc = s.pc + 1 →
      Sim Main.ctl (w.unit L) L (w.env L) (lowered z) t m post) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered (.ifPos r x z)) s (Comp.pay 3 m)
      (fun y u => ∃ v, post y v ∧ u = v.update Main.ctl 1) := by
  rw [lowered_ifPos]
  let t := testState r.val (s.pc + (lowered z).size + 3) s
  have tpc : t.pc = s.pc + 1 := by simp [t,testState_pc,neg]
  obtain ⟨j,stops,val,hold,time,pre⟩ := no t rfl rfl tpc
  let target := s.pc + (lowered z).size + 3 + (lowered x).size
  have fst : (j.map fun p => ((3+p.1.1,transfer Main.ctl target p.1.2),p.2)).map Prod.fst =
      (j.map Prod.fst).map fun q => (3+q.1,transfer Main.ctl target q.2) := by
    rw [PMF.map_comp,PMF.map_comp]
    rfl
  unfold Sim
  refine ⟨j.map fun p => ((3+p.1.1,transfer Main.ctl target p.1.2),p.2),?_,?_,?_,?_,?_⟩
  · rw [fst]
    exact StopsAt.ifFalse live neg stops
  · rw [PMF.map_comp,Comp.value_pay]
    exact val
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact ⟨_,hold q hq,rfl⟩
  · intro place p hp K bound
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    have supported : q.2 ∈ m.value.support := by rw [← val]; exact mem_snd hq
    obtain ⟨enough,budget⟩ := pay_budget supported bound
    have paid : t.time ≤ s.time + w.unit L := testTime (by omega) (r.isLt.trans reg) word
    have inner := time (by omega) q hq _ budget
    have back : (transfer Main.ctl target q.1.2).time ≤ q.1.2.time + 2 * w.unit L :=
      transferTime (by dsimp only [target]; omega) reg
    have total := pay_total (w.unit L) enough
    dsimp only; omega
  · intro prog placed place cells width hc hw
    change s.pc + ((lowered x).size+(lowered z).size+3) ≤ L at place
    obtain ⟨head,branch,back,_⟩ := Returning.if_parts placed
    have inner := pre prog (by rw [tpc]; exact branch) (by omega) cells width hc hw
    have first := one prog s _ cells width head
      (show r.val < cells from (r.isLt.trans reg).trans_le hc)
    have mid := continues_then (n := 2) (g := fun p => transfer Main.ctl target p.1.2) inner (by
      intro p hp
      have rl := stops_running stops _ (mem_fst hp)
      have placed' : At prog p.1.2.pc [.const Main.ctl 1,.jmpPos Main.ctl target] := by
        rw [stops_pc stops _ (mem_fst hp),tpc]; exact back
      exact ⟨run_transfer prog Main.ctl target p.1.2 rl placed',
        transfer_prefix prog p.1.2 Main.ctl target cells width rl placed' (reg.trans_le hc)
          ((env_width_pos w L).trans hw)⟩)
    have h := continues_after (test_run live head) first mid
    have count : ∀ n : ℕ, 1+(n+2) = 3+n := fun n => by omega
    simp only [count] at h
    rw [PMF.map_comp]
    exact h

theorem Sim.whileDone (live : s.halted = false) (neg : ¬0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width) (y : β) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) s (Comp.pay 3 (Comp.pure y))
      (fun y' u => y' = y ∧ u = s.mem.update Main.ctl 1) := by
  exact Sim.ofSteps (Steps.whileDone neg reg word) s rfl live le_rfl y

/-- One taken iteration. The remainder is any contract of the same loop text
at the state after the charged back edge. -/
theorem Sim.whileMore {mb : Comp γ} {f : γ → Comp β} {mid : γ → Memory → Prop}
    (live : s.halted = false) (pos : 0 < s.mem r.val) (reg : Main.ctl < w.hi)
    (word : bits (s.mem r.val) ≤ (w.env 0).width)
    (step : ∀ t : State, t.mem = s.mem → t.halted = false → t.pc = s.pc + 3 →
      Sim Main.ctl (w.unit L) L (w.env L) (lowered body) t mb mid)
    (rest : ∀ y (t : State), y ∈ mb.value.support → t.halted = false → t.pc = s.pc →
      (∃ v, mid y v ∧ t.mem = v.update Main.ctl 1) →
      Sim Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) t (f y) post) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) s
      (Comp.pay 3 (mb.bind f)) post := by
  rw [lowered_whilePos] at rest ⊢
  let t := Returning.loopTest r.val s
  have tpc : t.pc = s.pc + 3 := by simp [t,Returning.loopTest,testState_pc,pos]
  obtain ⟨jb,stopsB,valB,holdB,timeB,preB⟩ := step t rfl rfl tpc
  have inB : ∀ p ∈ jb.support, p.2 ∈ mb.value.support := fun p hp => by
    rw [← valB]; exact mem_snd hp
  have pcB := stops_pc stopsB
  have sub : ∀ p ∈ jb.support, Sim Main.ctl (w.unit L) L (w.env L)
      (Stmt.whilePos r.val (lowered body)) (Returning.loopReturn Main.ctl s p.1.2) (f p.2) post :=
    fun p hp => rest p.2 _ (inB p hp) rfl (Returning.loopReturn_pc ..) ⟨_,holdB p hp,rfl⟩
  obtain ⟨jr,hjr⟩ := choose_sim jb.support_nonempty
    (st := fun p => Returning.loopReturn Main.ctl s p.1.2) (g := fun p => f p.2) sub
  obtain ⟨next,eqn,stopsR⟩ := exists_next
    (st := fun q => Returning.loopReturn Main.ctl s q.2) (fun p hp => (hjr p hp).1)
  have fst : (jb.bind fun p => (jr p).map fun q => ((p.1.1+3+q.1.1,q.1.2),q.2)).map Prod.fst =
      jb.bind fun p => ((jr p).map Prod.fst).map fun y => (p.1.1+3+y.1,y.2) := by
    simp only [PMF.map_bind,PMF.map_comp]
    rfl
  unfold Sim
  refine ⟨jb.bind fun p => (jr p).map fun q => ((p.1.1+3+q.1.1,q.1.2),q.2),?_,?_,?_,?_,?_⟩
  · have law : (jb.bind fun p => ((jr p).map Prod.fst).map fun y => (p.1.1+3+y.1,y.2)) =
        (jb.map Prod.fst).bind fun x => (next x).map fun y => (x.1+3+y.1,y.2) := by
      rw [PMF.bind_map]
      apply bind_congr_support
      intro p hp
      change ((jr p).map Prod.fst).map _ = (next p.1).map _
      rw [eqn p hp]
    rw [fst,law]
    exact StopsAt.whileMore live pos stopsB next stopsR
  · rw [PMF.map_bind,Comp.value_pay,Comp.value_bind,← valB,PMF.bind_map]
    apply bind_congr_support
    intro p hp
    rw [PMF.map_comp]
    exact (hjr p hp).2.1
  · intro p hp
    obtain ⟨u,hu,mapped⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mapped
    exact (hjr u hu).2.2.1 q hq
  · intro place p hp K bound
    obtain ⟨u,hu,mapped⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mapped
    have again : (Returning.loopReturn Main.ctl s u.1.2).pc +
        (Stmt.whilePos r.val (lowered body)).size ≤ L := by
      rw [Returning.loopReturn_pc]; exact place
    change s.pc + ((lowered body).size+5) ≤ L at place
    have final : q.2 ∈ (f u.2).value.support := by
      rw [← (hjr u hu).2.1]; exact mem_snd hq
    have output : q.2 ∈ (mb.bind f).value.support := by
      rw [Comp.value_bind]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,inB u hu,final⟩
    obtain ⟨overhead,budget⟩ := pay_budget output bound
    obtain ⟨i,j,bi,bj,ij⟩ := Comp.bind_output_costs mb f (inB u hu) final budget
    have pc := pcB _ (mem_fst hu)
    have testCost : t.time ≤ s.time + w.unit L := testTime (by omega) (r.isLt.trans reg) word
    have bodyCost := timeB (by omega) u hu i bi
    have back : (Returning.loopReturn Main.ctl s u.1.2).time ≤ u.1.2.time + 2 * w.unit L :=
      transferTime (target := s.pc) (by omega) reg
    have restCost := (hjr u hu).2.2.2.1 again q hq j bj
    have total := pay_total (w.unit L) overhead
    have parts := Nat.mul_le_mul_left (w.unit L) ij
    rw [Nat.mul_add] at parts
    dsimp only; omega
  · intro prog placed place cells width hc hw
    have again : ∀ v : State, (Returning.loopReturn Main.ctl s v).pc +
        (Stmt.whilePos r.val (lowered body)).size ≤ L := fun v => by
      rw [Returning.loopReturn_pc]; exact place
    change s.pc + ((lowered body).size+5) ≤ L at place
    obtain ⟨head,_,branch,edge⟩ := At.whileParts placed
    have inner := preB prog (by rw [tpc]; exact branch) (by omega) cells width hc hw
    have first := one prog s _ cells width head
      (show r.val < cells from (r.isLt.trans reg).trans_le hc)
    have mid := continues_then (n := 2) (g := fun p => Returning.loopReturn Main.ctl s p.1.2) inner (by
      intro p hp
      have rl := stops_running stopsB _ (mem_fst hp)
      have placed' : At prog p.1.2.pc [.const Main.ctl 1,.jmpPos Main.ctl s.pc] := by
        rw [pcB _ (mem_fst hp),tpc]; exact edge
      exact ⟨run_transfer prog Main.ctl s.pc p.1.2 rl placed',
        transfer_prefix prog p.1.2 Main.ctl s.pc cells width rl placed' (reg.trans_le hc)
          ((env_width_pos w L).trans hw)⟩)
    have h := continues_after (test_run live head) first mid
    have all := Continues.bind_map (b := fun p => (jr p).map Prod.fst) h (by
      intro p hp
      exact (hjr p hp).2.2.2.2 prog (by rw [Returning.loopReturn_pc]; exact placed) (again _)
        cells width hc hw)
    have count : ∀ n k : ℕ, 1+(n+2)+k = n+3+k := fun n k => by omega
    simp only [count] at all
    rw [fst]
    exact all

end Control

/-- Pointwise contracts at every framed entry give the frozen contract of the
canonical execution. Halted entries use the law of their live copy. -/
theorem Sim.toRefines {α : Type} {pre : Memory → Prop} {K : ℕ} {P : α → HProp} {Q : β → HProp}
    {decode : Memory → β} {f : α → Comp β}
    (h : Halts ctl code pre K) (valid : ∀ x mem, holds (P x) mem → pre mem)
    (unique : ∀ y mem, holds (Q y) mem → decode mem = y)
    (sim : ∀ x (s : State) F, holds (P x ∗ F) s.mem → s.halted = false →
      Sim ctl U L e code s (f x) (fun y u => holds (Q y ∗ F) u)) :
    Refines (canon h) P Q decode f U L e := by
  refine ⟨valid,unique,?_,?_,?_,?_⟩
  · intro x s F hs z hz
    obtain ⟨j,stops,val,hold,time,pref⟩ := sim x (revive s) F hs rfl
    rw [canon_law h s (valid x _ (holds_left hs)) stops] at hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have out := hold p hp
    rw [unique _ _ (holds_left out)]
    exact out
  · intro x s F hs
    obtain ⟨j,stops,val,hold,time,pref⟩ := sim x (revive s) F hs rfl
    rw [canon_law h s (valid x _ (holds_left hs)) stops,PMF.map_comp,← val]
    exact map_on_support j fun p hp => unique _ _ (holds_left (hold p hp))
  · intro x s F hs live place z hz bound limit
    obtain ⟨j,stops,val,hold,time,pref⟩ := sim x s F hs live
    rw [canon_law h s (valid x _ (holds_left hs)) (by rw [revive_of_live live]; exact stops)] at hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [unique _ _ (holds_left (hold p hp))] at limit
    exact time place p hp bound limit
  · intro x prog s F hs live placed place cells width hc hw
    obtain ⟨j,stops,val,hold,time,pref⟩ := sim x s F hs live
    rw [canon_law h s (valid x _ (holds_left hs)) (by rw [revive_of_live live]; exact stops)]
    exact pref prog placed place cells width hc hw

end LinftySVP.Layered.Main.Impl.Compose
