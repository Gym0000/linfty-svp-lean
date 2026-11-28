import LinftySVP.Layered.Impl.Build.Sim

/-! Uniform fuel for composite texts. `Within` is a stopping law with a known
fuel from one live state. `USim` adds one fuel shared by every live state of
a memory predicate to the pointwise contract `Sim`. A composite proof in
`USim` therefore yields the termination witness and the frozen refinement of
the canonical execution from the same derivation. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit Compose

variable {code a b body : Stmt} {s : State} {r : ℕ}

/-- The fragment stops from the live state `s` within fuel `B`. -/
def Within (code : Stmt) (s : State) (B : ℕ) : Prop :=
  ∃ law, StopsWithin Main.ctl code s law B

theorem Within.mono {B B' : ℕ} (h : Within code s B) (le : B ≤ B') : Within code s B' := by
  obtain ⟨law,h⟩ := h
  exact ⟨law,h.mono le⟩

theorem Within.ofReturning {p : Memory → Prop} (c : Returning Main.ctl code p) (s : State)
    (hs : p s.mem) (live : s.halted = false) {B : ℕ} (hb : c.bound s ≤ B) : Within code s B :=
  ⟨_,(StopsWithin.ofReturning c s hs live).mono hb⟩

theorem Within.ofSteps {w : Window} {t : Text} {mem u : Memory} {k : ℕ}
    (h : Steps w t mem u k) (s : State) (hs : s.mem = mem) (live : s.halted = false) :
    Within (lowered t) s k := by
  obtain ⟨z,_,zpc,zlive,span⟩ := h s hs
  refine ⟨PMF.pure (k,z),live,?_,?_,?_,?_⟩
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

private theorem choose_next {code : Stmt} {W : ℕ} {la : PMF (ℕ × State)}
    (hb : ∀ x ∈ la.support, Within code x.2 W) :
    ∃ next : ℕ × State → PMF (ℕ × State),
      ∀ x ∈ la.support, StopsWithin Main.ctl code x.2 (next x) W := by
  classical
  refine ⟨fun x => if hx : x ∈ la.support then (hb x hx).choose else PMF.pure x,fun x hx => ?_⟩
  simp only [dite_eq_left hx]
  exact (hb x hx).choose_spec

theorem Within.seq {la : PMF (ℕ × State)} {A W : ℕ} (ha : StopsWithin Main.ctl a s la A)
    (hb : ∀ x ∈ la.support, Within b x.2 W) : Within (.seq a b) s (A+W) := by
  obtain ⟨next,hb⟩ := choose_next hb
  refine ⟨la.bind fun x => (next x).map fun y => (x.1+y.1,y.2),ha.live,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have h1 := ha.within x hx
    have h2 := (hb x hx).within y hy
    dsimp only
    omega
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [(hb x hx).return_pc y hy,ha.return_pc x hx]
    simp [Stmt.size,Nat.add_assoc]
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hb x hx).running y hy
  · intro P fuel hp hf
    rw [ha.correct P fuel hp.first (by omega),PMF.bind_bind]
    apply bind_congr_support
    intro x hx
    have hxb := ha.within x hx
    rw [(hb x hx).correct P (fuel - x.1)
      (by simpa only [ha.return_pc x hx] using hp.second) (by omega),PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    congr 1
    omega

theorem Within.ifTrue {B : ℕ} (live : s.halted = false) (pos : 0 < s.mem r)
    (h : Within a (testState r (s.pc+b.size+3) s) B) : Within (.ifPos r a b) s (1+B) := by
  obtain ⟨la,h⟩ := h
  have hupc : (testState r (s.pc+b.size+3) s).pc = s.pc + b.size + 3 := by
    rw [testState_pc,ite_eq_left pos]
  refine ⟨la.map fun z => (1+z.1,z.2),live,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have h1 := h.within x hx
    dsimp only
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [h.return_pc x hx,hupc]
    simp [Stmt.size]
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h.running x hx
  · intro P fuel hcode hf
    obtain ⟨hhead,_,_,hyes⟩ := Returning.if_parts hcode
    have hfirst : run P 1 s = PMF.pure (testState r (s.pc+b.size+3) s) := by
      rw [run_one]
      exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
    rw [show fuel = 1 + (fuel - 1) by omega,run_add,hfirst,PMF.pure_bind,
      h.correct P (fuel - 1) (by simpa only [hupc] using hyes) (by omega),PMF.bind_map]
    congr 1
    funext x
    simp only [Function.comp_def]
    congr 1
    omega

theorem Within.ifFalse {B : ℕ} (live : s.halted = false) (neg : ¬0 < s.mem r)
    (h : Within b (testState r (s.pc+b.size+3) s) B) : Within (.ifPos r a b) s (3+B) := by
  obtain ⟨lb,h⟩ := h
  have hupc : (testState r (s.pc+b.size+3) s).pc = s.pc + 1 := by
    rw [testState_pc,ite_eq_right neg]
  refine ⟨lb.map fun z => (3+z.1,transfer Main.ctl (s.pc+b.size+3+a.size) z.2),live,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have h1 := h.within x hx
    dsimp only
    omega
  · intro z hz
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    simp [Stmt.size]
    omega
  · intro z hz
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rfl
  · intro P fuel hcode hf
    obtain ⟨hhead,hno,htransfer,_⟩ := Returning.if_parts hcode
    have hfirst : run P 1 s = PMF.pure (testState r (s.pc+b.size+3) s) := by
      rw [run_one]
      exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
    rw [show fuel = 1 + (fuel - 1) by omega,run_add,hfirst,PMF.pure_bind,
      h.correct P (fuel - 1) (by simpa only [hupc] using hno) (by omega),PMF.bind_map]
    apply bind_congr_support
    intro x hx
    have hb := h.within x hx
    change run P (fuel - 1 - x.1) x.2 = _
    rw [show fuel - 1 - x.1 = 2 + (fuel - (3 + x.1)) by omega,run_add,
      run_transfer P Main.ctl (s.pc + b.size + 3 + a.size) x.2 (h.running x hx)
        (by simpa only [h.return_pc x hx,hupc] using htransfer),PMF.pure_bind]
    simp only [Function.comp_def]
    congr 1
    omega

theorem Within.whileDone (live : s.halted = false) (neg : ¬0 < s.mem r) :
    Within (.whilePos r body) s 3 := by
  refine ⟨PMF.pure (3,loopExit Main.ctl r body s),live,?_,?_,?_,?_⟩
  · intro z hz
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    exact le_rfl
  · intro z hz
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    simp [loopExit,Stmt.size,Nat.add_assoc]
  · intro z hz
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    rfl
  · intro P fuel hc hf
    rw [show fuel = 3 + (fuel - 3) by omega,run_add,
      run_while_false P Main.ctl r body s live hc neg]
    simp

theorem Within.whileMore {lb : PMF (ℕ × State)} {B W : ℕ} (live : s.halted = false)
    (pos : 0 < s.mem r) (hb : StopsWithin Main.ctl body (Returning.loopTest r s) lb B)
    (hw : ∀ x ∈ lb.support,
      Within (.whilePos r body) (Returning.loopReturn Main.ctl s x.2) W) :
    Within (.whilePos r body) s (B+3+W) := by
  classical
  have chosen : ∃ next : ℕ × State → PMF (ℕ × State), ∀ x ∈ lb.support,
      StopsWithin Main.ctl (.whilePos r body) (Returning.loopReturn Main.ctl s x.2) (next x) W :=
    ⟨fun x => if hx : x ∈ lb.support then (hw x hx).choose else PMF.pure x,fun x hx => by
      simp only [dite_eq_left hx]
      exact (hw x hx).choose_spec⟩
  obtain ⟨next,hw⟩ := chosen
  have htestpc : (Returning.loopTest r s).pc = s.pc + 3 := by
    simp [Returning.loopTest,testState_pc,pos]
  refine ⟨lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2),live,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have h1 := hb.within x hx
    have h2 := (hw x hx).within y hy
    dsimp only
    omega
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [(hw x hx).return_pc y hy,Returning.loopReturn_pc]
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hw x hx).running y hy
  · intro P fuel hc hf
    obtain ⟨hhead,_,hbody,hback⟩ := hc.whileParts
    have htest : run P 1 s = PMF.pure (Returning.loopTest r s) := by
      rw [run_one]
      exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
    rw [show fuel = 1 + (fuel - 1) by omega,run_add,htest,PMF.pure_bind,
      hb.correct P (fuel - 1) (by simpa only [htestpc] using hbody) (by omega),
      PMF.bind_bind]
    apply bind_congr_support
    intro x hx
    have hxb := hb.within x hx
    have hxpc := hb.return_pc x hx
    rw [show fuel - 1 - x.1 = 2 + (fuel - (x.1 + 3)) by omega,run_add,
      run_transfer P Main.ctl s.pc x.2 (hb.running x hx) (by simpa only [hxpc,htestpc] using hback),
      PMF.pure_bind]
    change run P (fuel - (x.1 + 3)) (Returning.loopReturn Main.ctl s x.2) = _
    rw [(hw x hx).correct P (fuel - (x.1 + 3))
      (by simpa only [Returning.loopReturn_pc] using hc) (by omega),PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    congr 1
    omega

/-! ### Reachable returns of a pointwise contract -/

section Reach
variable {ctl U L : ℕ} {e : Envelope} {β : Type} {m : Comp β} {post : β → Memory → Prop}

/-- Every return of the unique stopping law carries a supported model value. -/
theorem sim_reach (h : Sim ctl U L e code s m post) {law : PMF (ℕ × State)}
    (hl : StopsAt ctl code s law) :
    ∀ x ∈ law.support, ∃ y ∈ m.value.support, post y x.2.mem := by
  obtain ⟨j,stops,val,hold,_,_⟩ := h
  intro x hx
  rw [← (StopsAt.unique stops hl)] at hx
  obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact ⟨p.2,by rw [← val]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩,hold p hp⟩

/-- A model refined at one live state has finitely many values, provided the
returned memory determines the value. -/
theorem sim_finite (h : Sim ctl U L e code s m post)
    (det : ∀ y y' u, post y u → post y' u → y = y') : m.value.support.Finite := by
  obtain ⟨j,stops,val,hold,_,_⟩ := h
  have inj : Set.InjOn Prod.fst j.support := by
    intro p hp q hq eq
    exact Prod.ext eq (det p.2 q.2 p.1.2.mem (hold p hp) (by rw [eq]; exact hold q hq))
  have jfin : j.support.Finite := by
    apply Set.Finite.of_finite_image _ inj
    rw [← PMF.support_map]
    exact stops.finite
  rw [← val,PMF.support_map]
  exact jfin.image _

end Reach

/-! ### Uniform contracts -/

/-- One fuel for all live states of `Pre`, and the pointwise contract at each. -/
def USim (w : Window) (L : ℕ) (code : Stmt) (Pre : Memory → Prop) {β : Type} (m : Comp β)
    (post : β → Memory → Prop) : Prop :=
  ∃ B, ∀ s : State, Pre s.mem → s.halted = false →
    Sim Main.ctl (w.unit L) L (w.env L) code s m post ∧ Within code s B

variable {w : Window} {L : ℕ} {β γ : Type} {Pre Pre' : Memory → Prop} {m m' : Comp β}
  {post post' : β → Memory → Prop}

theorem USim.weaken (h : USim w L code Pre m post) (pre : ∀ mem, Pre' mem → Pre mem)
    (value : m.value = m'.value)
    (larger : ∀ y k, (y,k) ∈ m.dist.support → ∃ j, (y,j) ∈ m'.dist.support ∧ k ≤ j)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post' y u) :
    USim w L code Pre' m' post' := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,fun s hs live => ⟨Sim.weaken (h s (pre _ hs) live).1 value larger hpost,(h s (pre _ hs) live).2⟩⟩

theorem USim.imp (h : USim w L code Pre m post) (pre : ∀ mem, Pre' mem → Pre mem)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post' y u) :
    USim w L code Pre' m post' :=
  h.weaken pre rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) hpost

/-- A deterministic path from every memory of `Pre`, charged `c` operations. -/
theorem USim.ofPath {t : Text} {c : ℕ} (y : β) {out : Memory → Prop}
    (h : ∀ mem, Pre mem → ∃ u k, Steps w t mem u k ∧ k ≤ c ∧ out u) :
    USim w L (lowered t) Pre (Comp.pay c (Comp.pure y)) (fun y' u => y' = y ∧ out u) := by
  refine ⟨c,fun s hs live => ?_⟩
  obtain ⟨u,k,steps,le,good⟩ := h s.mem hs
  refine ⟨?_,(Within.ofSteps steps s rfl live).mono le⟩
  exact Sim.weaken (Sim.ofSteps (L := L) steps s rfl live le y) rfl (fun _ k hk => ⟨k,hk,le_rfl⟩)
    (fun y' v _ hv => ⟨hv.1,hv.2 ▸ good⟩)

/-- A child component at one logical input and one caller frame. -/
theorem USim.ofComponent {t : Text} {p : Protocol} (comp : Component t p w L) (x : p.In)
    (F : HProp) :
    USim w L (lowered t) (fun mem => holds (p.pre x ∗ F) mem) (p.model x)
      (fun y u => holds (p.post y ∗ F) u) := by
  refine ⟨comp.certificate.ceiling,fun s hs live => ?_⟩
  have entry : p.entry s.mem := ⟨x,holds_left hs⟩
  exact ⟨Sim.ofRefines comp.refines x s F hs live,
    Within.ofReturning comp.certificate.exec s entry live (comp.certificate.bounded s entry)⟩

/-- A child component whose caller frame is read from the entry memory. -/
theorem USim.ofFramed {t : Text} {p : Protocol} (comp : Component t p w L) (x : p.In)
    {out : p.Out → Memory → Prop}
    (frame : ∀ mem, Pre mem → ∃ F : HProp, holds (p.pre x ∗ F) mem ∧
      ∀ y ∈ (p.model x).value.support, ∀ u, holds (p.post y ∗ F) u → out y u) :
    USim w L (lowered t) Pre (p.model x) out := by
  refine ⟨comp.certificate.ceiling,fun s hs live => ?_⟩
  obtain ⟨F,hf,good⟩ := frame s.mem hs
  have entry : p.entry s.mem := ⟨x,holds_left hf⟩
  exact ⟨Sim.weaken (Sim.ofRefines comp.refines x s F hf live) rfl (fun _ k hk => ⟨k,hk,le_rfl⟩)
      (fun y u hy hu => good y hy u hu),
    Within.ofReturning comp.certificate.exec s entry live (comp.certificate.bounded s entry)⟩

/-- Sequencing. The second fuel is taken over the finitely many model values
of the first part, which the machine exhibits at any one live entry. -/
theorem USim.bind {mid : β → Memory → Prop} {f : β → Comp γ} {post₂ : γ → Memory → Prop}
    (ha : USim w L a Pre m mid) (det : ∀ y y' u, mid y u → mid y' u → y = y')
    (hb : ∀ y ∈ m.value.support, USim w L b (mid y) (f y) post₂) :
    USim w L (.seq a b) Pre (m.bind f) post₂ := by
  classical
  obtain ⟨A,ha⟩ := ha
  by_cases ne : ∃ s : State, Pre s.mem ∧ s.halted = false
  · obtain ⟨s₀,pre₀,live₀⟩ := ne
    have fin := sim_finite (ha s₀ pre₀ live₀).1 det
    let fuel : β → ℕ := fun y => if hy : y ∈ m.value.support then (hb y hy).choose else 0
    let W := fin.toFinset.sup fuel
    have fuel_le : ∀ y ∈ m.value.support, fuel y ≤ W := fun y hy =>
      Finset.le_sup (f := fuel) (fin.mem_toFinset.mpr hy)
    have spec : ∀ y (hy : y ∈ m.value.support) (t : State), mid y t.mem → t.halted = false →
        Sim Main.ctl (w.unit L) L (w.env L) b t (f y) post₂ ∧ Within b t W := by
      intro y hy t ht live
      have h := (hb y hy).choose_spec t ht live
      refine ⟨h.1,Within.mono ?_ (fuel_le y hy)⟩
      simpa only [fuel,dite_eq_left hy] using h.2
    refine ⟨A+W,fun s hs live => ?_⟩
    have sim : Sim Main.ctl (w.unit L) L (w.env L) a s m mid := (ha s hs live).1
    obtain ⟨la,stops⟩ := (ha s hs live).2
    refine ⟨Sim.bind sim fun y t hy tl _ ht => (spec y hy t ht tl).1,Within.seq stops ?_⟩
    intro x hx
    obtain ⟨y,hy,ht⟩ := sim_reach sim ⟨A,stops⟩ x hx
    exact (spec y hy x.2 ht (stops.running x hx)).2
  · exact ⟨0,fun s hs live => (ne ⟨s,hs,live⟩).elim⟩

private theorem lowered_ifPos (r : Fin 256) (x z : Text) :
    lowered (.ifPos r x z) = Stmt.ifPos r.val (lowered x) (lowered z) := by
  change Stmt.ifPos (bank.address 0 r) (lowered x) (lowered z) = _
  rw [show bank.address 0 r = r.val from Nat.zero_add _]

private theorem lowered_whilePos (r : Fin 256) (body : Text) :
    lowered (.whilePos r body) = Stmt.whilePos r.val (lowered body) := by
  change Stmt.whilePos (bank.address 0 r) (lowered body) = _
  rw [show bank.address 0 r = r.val from Nat.zero_add _]

section Control
variable {r : Fin 256} {x z body : Text}

theorem USim.ifTrue (pos : ∀ mem, Pre mem → 0 < mem r.val) (reg : Main.ctl < w.hi)
    (word : ∀ mem, Pre mem → bits (mem r.val) ≤ (w.env 0).width)
    (yes : USim w L (lowered x) Pre m post) :
    USim w L (lowered (.ifPos r x z)) Pre (Comp.pay 1 m) post := by
  obtain ⟨B,yes⟩ := yes
  refine ⟨1+B,fun s hs live => ⟨?_,?_⟩⟩
  · exact Sim.ifTrue live (pos _ hs) reg (word _ hs) fun t tm tl _ => (yes t (tm ▸ hs) tl).1
  · rw [lowered_ifPos]
    exact Within.ifTrue live (pos _ hs) (yes _ (by simpa using hs) rfl).2

theorem USim.ifFalse (neg : ∀ mem, Pre mem → ¬0 < mem r.val) (reg : Main.ctl < w.hi)
    (word : ∀ mem, Pre mem → bits (mem r.val) ≤ (w.env 0).width)
    (no : USim w L (lowered z) Pre m post) :
    USim w L (lowered (.ifPos r x z)) Pre (Comp.pay 3 m)
      (fun y u => ∃ v, post y v ∧ u = v.update Main.ctl 1) := by
  obtain ⟨B,no⟩ := no
  refine ⟨3+B,fun s hs live => ⟨?_,?_⟩⟩
  · exact Sim.ifFalse live (neg _ hs) reg (word _ hs) fun t tm tl _ => (no t (tm ▸ hs) tl).1
  · rw [lowered_ifPos]
    exact Within.ifFalse live (neg _ hs) (no _ (by simpa using hs) rfl).2

theorem USim.whileDone (y : β) (neg : ∀ mem, Pre mem → ¬0 < mem r.val) (reg : Main.ctl < w.hi)
    (word : ∀ mem, Pre mem → bits (mem r.val) ≤ (w.env 0).width) :
    USim w L (lowered (.whilePos r body)) Pre (Comp.pay 3 (Comp.pure y))
      (fun y' u => y' = y ∧ ∃ v, Pre v ∧ u = v.update Main.ctl 1) := by
  refine ⟨3,fun s hs live => ⟨?_,?_⟩⟩
  · exact Sim.weaken (Sim.whileDone (body := body) live (neg _ hs) reg (word _ hs) y) rfl
      (fun _ k hk => ⟨k,hk,le_rfl⟩) (fun y' u _ hu => ⟨hu.1,s.mem,hs,hu.2⟩)
  · rw [lowered_whilePos]
    exact Within.whileDone live (neg _ hs)

/-- One taken iteration followed by any uniform contract of the same loop. -/
theorem USim.whileMore {mb : Comp γ} {mid : γ → Memory → Prop} {f : γ → Comp β}
    (pos : ∀ mem, Pre mem → 0 < mem r.val) (reg : Main.ctl < w.hi)
    (word : ∀ mem, Pre mem → bits (mem r.val) ≤ (w.env 0).width)
    (step : USim w L (lowered body) Pre mb mid)
    (det : ∀ y y' u, mid y u → mid y' u → y = y')
    (rest : ∀ y ∈ mb.value.support, USim w L (lowered (.whilePos r body))
      (fun u => ∃ v, mid y v ∧ u = v.update Main.ctl 1) (f y) post) :
    USim w L (lowered (.whilePos r body)) Pre (Comp.pay 3 (mb.bind f)) post := by
  classical
  obtain ⟨B,step⟩ := step
  by_cases ne : ∃ s : State, Pre s.mem ∧ s.halted = false
  · obtain ⟨s₀,pre₀,live₀⟩ := ne
    have fin := sim_finite (step s₀ pre₀ live₀).1 det
    let fuel : γ → ℕ := fun y => if hy : y ∈ mb.value.support then (rest y hy).choose else 0
    let W := fin.toFinset.sup fuel
    have fuel_le : ∀ y ∈ mb.value.support, fuel y ≤ W := fun y hy =>
      Finset.le_sup (f := fuel) (fin.mem_toFinset.mpr hy)
    have spec : ∀ y (hy : y ∈ mb.value.support) (t : State),
        (∃ v, mid y v ∧ t.mem = v.update Main.ctl 1) → t.halted = false →
        Sim Main.ctl (w.unit L) L (w.env L) (lowered (.whilePos r body)) t (f y) post ∧
          Within (lowered (.whilePos r body)) t W := by
      intro y hy t ht live
      have h := (rest y hy).choose_spec t ht live
      refine ⟨h.1,Within.mono ?_ (fuel_le y hy)⟩
      simpa only [fuel,dite_eq_left hy] using h.2
    refine ⟨B+3+W,fun s hs live => ⟨?_,?_⟩⟩
    · exact Sim.whileMore live (pos _ hs) reg (word _ hs)
        (fun t tm tl _ => (step t (tm ▸ hs) tl).1)
        (fun y t hy tl _ ht => (spec y hy t ht tl).1)
    · have both := step (Returning.loopTest r.val s) (by simpa using hs) rfl
      have sim : Sim Main.ctl (w.unit L) L (w.env L) (lowered body) (Returning.loopTest r.val s) mb mid :=
        both.1
      obtain ⟨lb,stops⟩ := both.2
      rw [lowered_whilePos]
      refine Within.whileMore live (pos _ hs) stops ?_
      intro x hx
      obtain ⟨y,hy,ht⟩ := sim_reach sim ⟨B,stops⟩ x hx
      have h := (spec y hy (Returning.loopReturn Main.ctl s x.2) ⟨x.2.mem,ht,rfl⟩ rfl).2
      rwa [lowered_whilePos] at h
  · exact ⟨0,fun s hs live => (ne ⟨s,hs,live⟩).elim⟩

end Control

end LinftySVP.Layered.Main.Impl.Basic
