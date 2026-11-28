import LinftySVP.Layered.Impl.Kit

/-! Pointwise stopping laws. A placed fragment has at most one stopping law
from a live state, so separately constructed `Returning` certificates of the
same text agree. A termination witness therefore fixes a canonical execution. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds

/-- The stopping law of `code` from the single live state `s`, with fuel `B`. -/
structure StopsWithin (ctl : ℕ) (code : Stmt) (s : State) (law : PMF (ℕ × State)) (B : ℕ) : Prop where
  live : s.halted = false
  within : ∀ z ∈ law.support, z.1 ≤ B
  return_pc : ∀ z ∈ law.support, z.2.pc = s.pc + code.size
  running : ∀ z ∈ law.support, z.2.halted = false
  correct : ∀ P fuel, At P s.pc (fragment ctl code s.pc) → B ≤ fuel →
    run P fuel s = law.bind (fun z => run P (fuel - z.1) z.2)

def StopsAt (ctl : ℕ) (code : Stmt) (s : State) (law : PMF (ℕ × State)) : Prop :=
  ∃ B, StopsWithin ctl code s law B

variable {ctl r : ℕ} {code a b body : Stmt} {s : State} {law l₁ l₂ la lb : PMF (ℕ × State)}

theorem StopsWithin.mono {B B' : ℕ} (h : StopsWithin ctl code s law B) (le : B ≤ B') :
    StopsWithin ctl code s law B' :=
  ⟨h.live,fun z hz => (h.within z hz).trans le,h.return_pc,h.running,
    fun P fuel hp hf => h.correct P fuel hp (le.trans hf)⟩

theorem StopsWithin.ofReturning {p : Memory → Prop} (c : Returning ctl code p) (s : State)
    (hs : p s.mem) (live : s.halted = false) : StopsWithin ctl code s (c.law s) (c.bound s) :=
  ⟨live,c.within s hs,c.return_pc s hs,c.running s hs live,
    fun P fuel hp hf => c.correct P s fuel hs live hp hf⟩

theorem StopsAt.ofReturning {p : Memory → Prop} (c : Returning ctl code p) (s : State)
    (hs : p s.mem) (live : s.halted = false) : StopsAt ctl code s (c.law s) :=
  ⟨_,StopsWithin.ofReturning c s hs live⟩

/-! ### Machine facts behind uniqueness -/

private theorem state_ext {u v : State} (h1 : u.pc = v.pc) (h2 : u.mem = v.mem)
    (h3 : u.halted = v.halted) (h4 : u.time = v.time) (h5 : u.peak = v.peak) : u = v := by
  cases u; cases v
  simp only [FasterSVP.RAM.State.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem cost_pos (m : Memory) (i : Instr) : 0 < instructionCost m i := by
  cases i <;> simp only [FasterSVP.RAM.Instr.cost] <;> omega

/-- Either nothing was charged since `s`, or the live memory is inside the peak. -/
private def Grown (s u : State) : Prop :=
  (u.time = s.time ∧ u.peak = s.peak ∧ u.mem = s.mem) ∨ (s.time < u.time ∧ space u.mem ≤ u.peak)

private theorem Grown.time_le {s u : State} (h : Grown s u) : s.time ≤ u.time := by
  rcases h with h | h
  · exact h.1.ge
  · exact h.1.le

private theorem Grown.advance {s u : State} (h : Grown s u) (c pc : ℕ) (m : Memory) (hl : Bool)
    (hc : 0 < c) : Grown s (u.advance c pc m hl) :=
  Or.inr ⟨Nat.lt_of_le_of_lt h.time_le (Nat.lt_add_of_pos_right hc), le_max_right _ _⟩

private theorem step_grown (P : Program) {s u t : State} (h : Grown s u)
    (ht : t ∈ (step P u).support) : Grown s t := by
  unfold step FasterSVP.RAM.step at ht
  split at ht
  · simp only [PMF.mem_support_pure_iff] at ht
    subst t
    exact h
  · split at ht
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact h
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact h.advance _ _ _ _ (cost_pos _ _)
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact h.advance _ _ _ _ (cost_pos _ _)
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact h.advance _ _ _ _ (cost_pos _ _)

private theorem run_grown (P : Program) (n : ℕ) {s u t : State} (h : Grown s u)
    (ht : t ∈ (run P n u).support) : Grown s t := by
  induction n generalizing u with
  | zero =>
      have heq : t = u := by simpa only [run_zero, PMF.mem_support_pure_iff] using ht
      subst t
      exact h
  | succ n ih =>
      obtain ⟨v, hv, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      exact ih (step_grown P h hv) ht

private theorem step_support_finite (P : Program) (u : State) : (step P u).support.Finite := by
  unfold step FasterSVP.RAM.step
  split
  · rw [PMF.support_pure]; exact Set.finite_singleton _
  · split
    · rw [PMF.support_pure]; exact Set.finite_singleton _
    · rw [PMF.support_pure]; exact Set.finite_singleton _
    · rw [PMF.support_map]; exact (Set.toFinite _).image _
    · rw [PMF.support_pure]; exact Set.finite_singleton _

private theorem run_support_finite (P : Program) (n : ℕ) (u : State) :
    (run P n u).support.Finite := by
  induction n generalizing u with
  | zero => rw [run_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ n ih =>
      change ((step P u).bind (run P n)).support.Finite
      rw [PMF.support_bind]
      exact (step_support_finite P u).biUnion (fun v _ => ih v)

/-- Leaving the program text only raises the halt flag. -/
private theorem run_off_end (P : Program) (k : ℕ) (t : State) (hl : t.halted = false)
    (hpc : P[t.pc]? = none) : run P (k + 1) t = PMF.pure {t with halted := true} := by
  change (step P t).bind (run P k) = _
  have h : step P t = PMF.pure {t with halted := true} := by
    simp [FasterSVP.RAM.step, hl, hpc]
  rw [h, PMF.pure_bind]
  exact run_halted _ _ _ rfl

/-- One instruction of the observing chain: a jump whose two targets coincide. -/
private def hop (t : State) : State := deterministicState t (.jmpPos 0 (t.pc + 1))

private theorem hop_pc (t : State) : (hop t).pc = t.pc + 1 := by
  simp [hop, deterministicState, FasterSVP.RAM.Instr.exec, FasterSVP.RAM.State.advance]

private def hops : ℕ → State → State
  | 0, t => t
  | j + 1, t => hops j (hop t)

private def hopTime : ℕ → ℕ → Memory → ℕ
  | 0, _, _ => 0
  | j + 1, pc, m => instructionCost m (.jmpPos 0 (pc + 1)) + hopTime j (pc + 1) m

private theorem hops_pc (j : ℕ) (t : State) : (hops j t).pc = t.pc + j := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      show (hops j (hop t)).pc = t.pc + (j + 1)
      rw [ih, hop_pc]; omega

private theorem hops_mem (j : ℕ) (t : State) : (hops j t).mem = t.mem := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      show (hops j (hop t)).mem = t.mem
      rw [ih]; rfl

private theorem hops_time (j : ℕ) (t : State) :
    (hops j t).time = t.time + hopTime j t.pc t.mem := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      show (hops j (hop t)).time = t.time + hopTime (j + 1) t.pc t.mem
      rw [ih, hop_pc]
      show t.time + instructionCost t.mem (.jmpPos 0 (t.pc + 1)) + hopTime j (t.pc + 1) t.mem =
        t.time + (instructionCost t.mem (.jmpPos 0 (t.pc + 1)) + hopTime j (t.pc + 1) t.mem)
      omega

private theorem hops_peak_succ (j : ℕ) (t : State) :
    (hops (j + 1) t).peak = max t.peak (space t.mem) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      show (hops (j + 1) (hop t)).peak = max t.peak (space t.mem)
      rw [ih]
      show max (max t.peak (space t.mem)) (space t.mem) = max t.peak (space t.mem)
      rw [max_assoc, max_self]

private theorem run_chain (P : Program) (e N : ℕ)
    (hP : ∀ i < N, P[e + i]? = some (FasterSVP.RAM.Instr.jmpPos 0 (e + i + 1))) :
    ∀ (j i : ℕ) (t : State), t.halted = false → t.pc = e + i → i + j ≤ N →
      run P j t = PMF.pure (hops j t) := by
  intro j
  induction j with
  | zero => intro i t _ _ _; rfl
  | succ j ih =>
      intro i t hl hpc hle
      have hi : P[t.pc]? = some (FasterSVP.RAM.Instr.jmpPos 0 (t.pc + 1)) := by
        rw [hpc]; exact hP i (by omega)
      change (step P t).bind (run P j) = _
      rw [step_deterministic P t _ hl hi (by intro h; cases h) (by intro a h; cases h),
        PMF.pure_bind]
      exact ih (i + 1) (hop t) rfl (by rw [hop_pc, hpc]; omega) (by omega)

/-- The fragment placed at its own entry, followed by `N` observing jumps. -/
private def chainProg (ctl : ℕ) (code : Stmt) (pc N : ℕ) : Program :=
  (List.replicate pc FasterSVP.RAM.Instr.halt ++ fragment ctl code pc) ++
    (List.range N).map (fun i => FasterSVP.RAM.Instr.jmpPos 0 (pc + code.size + i + 1))

private theorem chainProg_length (ctl : ℕ) (code : Stmt) (pc N : ℕ) :
    (chainProg ctl code pc N).length = pc + code.size + N := by
  simp [chainProg, Nat.add_assoc]

private theorem chainProg_at (ctl : ℕ) (code : Stmt) (pc N : ℕ) :
    At (chainProg ctl code pc N) pc (fragment ctl code pc) := by
  have h : At (chainProg ctl code pc N) 0
      ((List.replicate pc FasterSVP.RAM.Instr.halt ++ fragment ctl code pc) ++
        (List.range N).map (fun i => FasterSVP.RAM.Instr.jmpPos 0 (pc + code.size + i + 1))) := At.self _
  simpa using h.left.right

private theorem chainProg_get (ctl : ℕ) (code : Stmt) (pc N i : ℕ) (hi : i < N) :
    (chainProg ctl code pc N)[pc + code.size + i]? =
      some (FasterSVP.RAM.Instr.jmpPos 0 (pc + code.size + i + 1)) := by
  unfold chainProg
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

/-- Pushing a law along a map injective on the supports loses nothing. -/
private theorem map_apply_of_injOn {α β : Type*} (p : PMF α) {f : α → β} {S : Set α}
    (hinj : Set.InjOn f S) (hp : ∀ a ∈ p.support, a ∈ S) {a : α} (ha : a ∈ S) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro x hx
    by_cases hxs : x ∈ p.support
    · have hne : f a ≠ f x := fun h => hx (hinj (hp x hxs) ha h.symm)
      simp [hne]
    · have h0 : p x = 0 := by simpa [PMF.mem_support_iff] using hxs
      simp [h0]

private theorem map_injOn_eq {α β : Type*} {p q : PMF α} {f : α → β} {S : Set α}
    (hinj : Set.InjOn f S) (hp : ∀ a ∈ p.support, a ∈ S) (hq : ∀ a ∈ q.support, a ∈ S)
    (h : p.map f = q.map f) : p = q := by
  ext a
  by_cases ha : a ∈ S
  · rw [← map_apply_of_injOn p hinj hp ha, ← map_apply_of_injOn q hinj hq ha, h]
  · have h1 : p a = 0 := by
      by_contra hne
      exact ha (hp a ((PMF.mem_support_iff _ _).2 hne))
    have h2 : q a = 0 := by
      by_contra hne
      exact ha (hq a ((PMF.mem_support_iff _ _).2 hne))
    rw [h1, h2]

private theorem common_bound {S : Set (ℕ × State)} (hS : S.Finite) {Q : ℕ × State → ℕ → Prop}
    (mono : ∀ x n m, Q x n → n ≤ m → Q x m) (h : ∀ x ∈ S, ∃ n, Q x n) :
    ∃ N, ∀ x ∈ S, Q x N := by
  classical
  choose! f hf using h
  exact ⟨hS.toFinset.sup f, fun x hx =>
    mono x _ _ (hf x hx) (Finset.le_sup (hS.mem_toFinset.2 hx))⟩

/-- A stopped outcome followed by the rest of the observing chain. -/
private def tailState (B : ℕ) (z : ℕ × State) : State := hops (B - z.1) z.2

private def GoodStop (code : Stmt) (s : State) (B : ℕ) (z : ℕ × State) : Prop :=
  z.1 ≤ B ∧ z.2.pc = s.pc + code.size ∧ z.2.halted = false ∧ Grown s z.2

private theorem peak_eq_of_grown {s u v : State} (hu : Grown s u) (hv : Grown s v)
    (ht : u.time = v.time)
    (hp : max u.peak (space u.mem) = max v.peak (space v.mem)) : u.peak = v.peak := by
  rcases hu with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases hv with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
  · rw [h2, k2]
  · omega
  · omega
  · rwa [max_eq_left h2, max_eq_left k2] at hp

private theorem tailState_injOn (code : Stmt) (s : State) (B : ℕ) :
    Set.InjOn (tailState B) {z | GoodStop code s B z} := by
  intro z hz w hw heq
  obtain ⟨hn, hupc, hul, hug⟩ := hz
  obtain ⟨hm, hvpc, hvl, hvg⟩ := hw
  simp only [tailState] at heq
  have hpc := congrArg FasterSVP.RAM.State.pc heq
  rw [hops_pc, hops_pc, hupc, hvpc] at hpc
  have hnm : z.1 = w.1 := by omega
  rw [hnm] at heq
  have hmem := congrArg FasterSVP.RAM.State.mem heq
  rw [hops_mem, hops_mem] at hmem
  have htime := congrArg FasterSVP.RAM.State.time heq
  rw [hops_time, hops_time, hupc, hvpc, hmem] at htime
  have htime' : z.2.time = w.2.time := by omega
  have hpeak : z.2.peak = w.2.peak := by
    have hp := congrArg FasterSVP.RAM.State.peak heq
    rcases Nat.eq_zero_or_pos (B - w.1) with h0 | hpos
    · rw [h0] at hp
      exact hp
    · obtain ⟨j, hj⟩ : ∃ j, B - w.1 = j + 1 := ⟨B - w.1 - 1, by omega⟩
      rw [hj, hops_peak_succ, hops_peak_succ] at hp
      exact peak_eq_of_grown hug hvg htime' hp
  exact Prod.ext hnm
    (state_ext (hupc.trans hvpc.symm) hmem (hul.trans hvl.symm) htime' hpeak)

private theorem StopsWithin.grown {B : ℕ} (h : StopsWithin ctl code s law B) (z : ℕ × State)
    (hz : z ∈ law.support) : Grown s z.2 := by
  have hc := h.correct (chainProg ctl code s.pc 0) (B + 1) (chainProg_at _ _ _ _)
    (Nat.le_succ B)
  have hnone : (chainProg ctl code s.pc 0)[z.2.pc]? = none := by
    rw [h.return_pc z hz]
    exact List.getElem?_eq_none (by rw [chainProg_length]; omega)
  have hmem : ({z.2 with halted := true} : State) ∈
      (run (chainProg ctl code s.pc 0) (B + 1) s).support := by
    rw [hc, PMF.mem_support_bind_iff]
    refine ⟨z, hz, ?_⟩
    have hk : B + 1 - z.1 = B - z.1 + 1 := by have := h.within z hz; omega
    rw [hk, run_off_end (chainProg ctl code s.pc 0) (B - z.1) z.2 (h.running z hz) hnone]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact (run_grown _ (B + 1) (Or.inl ⟨rfl, rfl, rfl⟩) hmem :
    Grown s {z.2 with halted := true})

private theorem StopsWithin.good {B : ℕ} (h : StopsWithin ctl code s law B) :
    ∀ z ∈ law.support, z ∈ {z | GoodStop code s B z} :=
  fun z hz => ⟨h.within z hz, h.return_pc z hz, h.running z hz, h.grown z hz⟩

/-- The whole law is visible in the machine run of the observing chain. -/
private theorem StopsWithin.map_tail {B : ℕ} (h : StopsWithin ctl code s law B) :
    law.map (tailState B) = run (chainProg ctl code s.pc B) B s := by
  rw [h.correct (chainProg ctl code s.pc B) B (chainProg_at ctl code s.pc B) le_rfl,
    ← PMF.bind_pure_comp]
  apply bind_congr_support
  intro z hz
  exact (run_chain _ (s.pc + code.size) B (fun i hi => chainProg_get ctl code s.pc B i hi)
    (B - z.1) 0 z.2 (h.running z hz) (h.return_pc z hz) (by omega)).symm

/-- The machine determines both the step count and the complete returned state. -/
theorem StopsAt.unique (h₁ : StopsAt ctl code s l₁) (h₂ : StopsAt ctl code s l₂) : l₁ = l₂ := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  have k₁ := h₁.mono (le_max_left B₁ B₂)
  have k₂ := h₂.mono (le_max_right B₁ B₂)
  exact map_injOn_eq (tailState_injOn code s (max B₁ B₂)) k₁.good k₂.good
    (k₁.map_tail.trans k₂.map_tail.symm)

theorem StopsAt.finite (h : StopsAt ctl code s law) : law.support.Finite := by
  obtain ⟨B, h⟩ := h
  have himg : (tailState B '' law.support).Finite := by
    rw [← PMF.support_map, h.map_tail]
    exact run_support_finite _ _ _
  exact Set.Finite.of_finite_image himg ((tailState_injOn code s B).mono h.good)

theorem StopsWithin.seqWithFuel {A W : ℕ}
    (ha : StopsWithin ctl a s la A) (next : ℕ × State → PMF (ℕ × State))
    (hb : ∀ x ∈ la.support, StopsWithin ctl b x.2 (next x) W) :
    StopsWithin ctl (.seq a b) s (la.bind fun x => (next x).map fun y => (x.1+y.1,y.2)) (A+W) := by
  have outcome (z : ℕ × State) (hz : z ∈ (la.bind fun x => (next x).map fun y => (x.1+y.1,y.2)).support) :
      z.1 ≤ A+W ∧ z.2.pc = s.pc + (.seq a b : Stmt).size ∧ z.2.halted = false := by
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    refine ⟨Nat.add_le_add (ha.within x hx) ((hb x hx).within y hy),?_,(hb x hx).running y hy⟩
    rw [(hb x hx).return_pc y hy, ha.return_pc x hx]
    simp [Stmt.size, Nat.add_assoc]
  refine ⟨ha.live,fun z hz => (outcome z hz).1,fun z hz => (outcome z hz).2.1,
    fun z hz => (outcome z hz).2.2,?_⟩
  intro P fuel hp hf
  rw [ha.correct P fuel hp.first (by omega), PMF.bind_bind]
  apply bind_congr_support
  intro x hx
  have hxb := ha.within x hx
  rw [(hb x hx).correct P (fuel - x.1)
    (by simpa only [ha.return_pc x hx] using hp.second) (by omega), PMF.bind_map]
  congr 1
  funext y
  simp only [Function.comp_def]
  congr 1
  omega

theorem StopsAt.seq (ha : StopsAt ctl a s la) (next : ℕ × State → PMF (ℕ × State))
    (hb : ∀ x ∈ la.support, StopsAt ctl b x.2 (next x)) :
    StopsAt ctl (.seq a b) s (la.bind fun x => (next x).map fun y => (x.1+y.1,y.2)) := by
  have hfin := ha.finite
  obtain ⟨A, ha⟩ := ha
  obtain ⟨W, hb⟩ := common_bound hfin
    (Q := fun x n => StopsWithin ctl b x.2 (next x) n) (fun _ _ _ h le => h.mono le) hb
  exact ⟨_, StopsWithin.seqWithFuel ha next hb⟩

theorem StopsWithin.ifTrueWithFuel {B : ℕ} (live : s.halted = false)
    (pos : 0 < s.mem r) (h : StopsWithin ctl a (testState r (s.pc+b.size+3) s) la B) :
    StopsWithin ctl (.ifPos r a b) s (la.map fun z => (1+z.1,z.2)) (1+B) := by
  have hupc : (testState r (s.pc+b.size+3) s).pc = s.pc + b.size + 3 := by
    rw [testState_pc, ite_eq_left pos]
  have outcome (z : ℕ × State) (hz : z ∈ (la.map fun x => (1+x.1,x.2)).support) :
      z.1 ≤ 1+B ∧ z.2.pc = s.pc + (.ifPos r a b : Stmt).size ∧ z.2.halted = false := by
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    refine ⟨Nat.add_le_add_left (h.within x hx) 1,?_,h.running x hx⟩
    rw [h.return_pc x hx, hupc]
    simp [Stmt.size]
    omega
  refine ⟨live,fun z hz => (outcome z hz).1,fun z hz => (outcome z hz).2.1,
    fun z hz => (outcome z hz).2.2,?_⟩
  intro P fuel hcode hf
  obtain ⟨hhead, _, _, hyes⟩ := Returning.if_parts hcode
  have hfirst : run P 1 s = PMF.pure (testState r (s.pc+b.size+3) s) := by
    rw [run_one]
    exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
  rw [show fuel = 1 + (fuel - 1) by omega, run_add, hfirst, PMF.pure_bind,
    h.correct P (fuel - 1) (by simpa only [hupc] using hyes) (by omega), PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_def]
  congr 1
  omega

theorem StopsAt.ifTrue (live : s.halted = false) (pos : 0 < s.mem r)
    (h : StopsAt ctl a (testState r (s.pc+b.size+3) s) la) :
    StopsAt ctl (.ifPos r a b) s (la.map fun z => (1+z.1,z.2)) := by
  obtain ⟨B, h⟩ := h
  exact ⟨_, StopsWithin.ifTrueWithFuel live pos h⟩

theorem StopsWithin.ifFalseWithFuel {B : ℕ} (live : s.halted = false)
    (neg : ¬0 < s.mem r) (h : StopsWithin ctl b (testState r (s.pc+b.size+3) s) lb B) :
    StopsWithin ctl (.ifPos r a b) s
      (lb.map fun z => (3+z.1,transfer ctl (s.pc+b.size+3+a.size) z.2)) (3+B) := by
  have hupc : (testState r (s.pc+b.size+3) s).pc = s.pc + 1 := by
    rw [testState_pc, ite_eq_right neg]
  have outcome (z : ℕ × State)
      (hz : z ∈ (lb.map fun x => (3+x.1,transfer ctl (s.pc+b.size+3+a.size) x.2)).support) :
      z.1 ≤ 3+B ∧ z.2.pc = s.pc + (.ifPos r a b : Stmt).size ∧ z.2.halted = false := by
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    refine ⟨Nat.add_le_add_left (h.within x hx) 3,?_,rfl⟩
    simp [Stmt.size]
    omega
  refine ⟨live,fun z hz => (outcome z hz).1,fun z hz => (outcome z hz).2.1,
    fun z hz => (outcome z hz).2.2,?_⟩
  intro P fuel hcode hf
  obtain ⟨hhead, hno, htransfer, _⟩ := Returning.if_parts hcode
  have hfirst : run P 1 s = PMF.pure (testState r (s.pc+b.size+3) s) := by
    rw [run_one]
    exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
  rw [show fuel = 1 + (fuel - 1) by omega, run_add, hfirst, PMF.pure_bind,
    h.correct P (fuel - 1) (by simpa only [hupc] using hno) (by omega), PMF.bind_map]
  apply bind_congr_support
  intro x hx
  have hb := h.within x hx
  change run P (fuel - 1 - x.1) x.2 = _
  rw [show fuel - 1 - x.1 = 2 + (fuel - (3 + x.1)) by omega, run_add,
    run_transfer P ctl (s.pc + b.size + 3 + a.size) x.2 (h.running x hx)
      (by simpa only [h.return_pc x hx, hupc] using htransfer), PMF.pure_bind]
  simp only [Function.comp_def]
  congr 1
  omega

theorem StopsAt.ifFalse (live : s.halted = false) (neg : ¬0 < s.mem r)
    (h : StopsAt ctl b (testState r (s.pc+b.size+3) s) lb) :
    StopsAt ctl (.ifPos r a b) s
      (lb.map fun z => (3+z.1,transfer ctl (s.pc+b.size+3+a.size) z.2)) := by
  obtain ⟨B, h⟩ := h
  exact ⟨_, StopsWithin.ifFalseWithFuel live neg h⟩

theorem StopsWithin.whileMoreWithFuel {B W : ℕ}
    (live : s.halted = false) (pos : 0 < s.mem r)
    (hb : StopsWithin ctl body (Returning.loopTest r s) lb B) (next : ℕ × State → PMF (ℕ × State))
    (hw : ∀ x ∈ lb.support, StopsWithin ctl (.whilePos r body) (Returning.loopReturn ctl s x.2) (next x) W) :
    StopsWithin ctl (.whilePos r body) s
      (lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2)) (B+3+W) := by
  have htestpc : (Returning.loopTest r s).pc = s.pc + 3 := by
    simp [Returning.loopTest, testState_pc, pos]
  have outcome (z : ℕ × State)
      (hz : z ∈ (lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2)).support) :
      z.1 ≤ B+3+W ∧ z.2.pc = s.pc + (.whilePos r body : Stmt).size ∧ z.2.halted = false := by
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    refine ⟨Nat.add_le_add (Nat.add_le_add_right (hb.within x hx) 3) ((hw x hx).within y hy),?_,(hw x hx).running y hy⟩
    rw [(hw x hx).return_pc y hy, Returning.loopReturn_pc]
  refine ⟨live,fun z hz => (outcome z hz).1,fun z hz => (outcome z hz).2.1,
    fun z hz => (outcome z hz).2.2,?_⟩
  intro P fuel hc hf
  obtain ⟨hhead, _, hbody, hback⟩ := hc.whileParts
  have htest : run P 1 s = PMF.pure (Returning.loopTest r s) := by
    rw [run_one]
    exact step_deterministic P s _ live hhead (by intro h; cases h) (by intro a h; cases h)
  rw [show fuel = 1 + (fuel - 1) by omega, run_add, htest, PMF.pure_bind,
    hb.correct P (fuel - 1) (by simpa only [htestpc] using hbody) (by omega),
    PMF.bind_bind]
  apply bind_congr_support
  intro x hx
  have hxb := hb.within x hx
  have hxrun := hb.running x hx
  rw [show fuel - 1 - x.1 = 2 + (fuel - (x.1 + 3)) by omega, run_add,
    run_transfer P ctl s.pc x.2 hxrun (by simpa only [hb.return_pc x hx, htestpc] using hback),
    PMF.pure_bind]
  change run P (fuel - (x.1 + 3)) (Returning.loopReturn ctl s x.2) = _
  rw [(hw x hx).correct P (fuel - (x.1 + 3))
    (by simpa only [Returning.loopReturn_pc] using hc) (by omega), PMF.bind_map]
  congr 1
  funext y
  simp only [Function.comp_def]
  congr 1
  omega

theorem StopsAt.whileMore (live : s.halted = false) (pos : 0 < s.mem r)
    (hb : StopsAt ctl body (Returning.loopTest r s) lb) (next : ℕ × State → PMF (ℕ × State))
    (hw : ∀ x ∈ lb.support, StopsAt ctl (.whilePos r body) (Returning.loopReturn ctl s x.2) (next x)) :
    StopsAt ctl (.whilePos r body) s
      (lb.bind fun x => (next x).map fun y => (x.1+3+y.1,y.2)) := by
  have hfin := hb.finite
  obtain ⟨B, hb⟩ := hb
  obtain ⟨W, hw⟩ := common_bound hfin
    (Q := fun x n => StopsWithin ctl (.whilePos r body) (Returning.loopReturn ctl s x.2) (next x) n)
    (fun _ _ _ h le => h.mono le) hw
  exact ⟨_, StopsWithin.whileMoreWithFuel live pos hb next hw⟩

/-- The same state with the halt flag cleared. -/
def revive (s : State) : State := {s with halted := false}

theorem revive_of_live {s : State} (h : s.halted = false) : revive s = s := by
  cases s; simp_all [revive]

/-- Every represented entry returns within one common fuel. -/
def Halts (ctl : ℕ) (code : Stmt) (pre : Memory → Prop) (K : ℕ) : Prop :=
  ∀ s : State, pre s.mem → s.halted = false → ∃ law, StopsWithin ctl code s law K

theorem Halts.ofReturning {pre : Memory → Prop} {K : ℕ} (c : Returning ctl code pre)
    (bound : ∀ s, pre s.mem → c.bound s ≤ K) : Halts ctl code pre K :=
  fun s hs live => ⟨_,(StopsWithin.ofReturning c s hs live).mono (bound s hs)⟩

open scoped Classical in
private theorem canon_spec {pre : Memory → Prop} {K : ℕ} (h : Halts ctl code pre K) (s : State)
    (hs : pre s.mem) :
    StopsWithin ctl code (revive s)
      (if hs : pre s.mem then Classical.choose (h (revive s) hs rfl) else PMF.pure (0, s)) K := by
  rw [dite_eq_left hs]
  exact Classical.choose_spec (h (revive s) hs rfl)

open scoped Classical in
/-- The canonical execution selected by a termination witness. A halted
state uses the law of its live copy. -/
def canon {pre : Memory → Prop} {K : ℕ} (h : Halts ctl code pre K) : Returning ctl code pre where
  law s := if hs : pre s.mem then Classical.choose (h (revive s) hs rfl) else PMF.pure (0, s)
  bound _ := K
  within s hs := (canon_spec h s hs).within
  return_pc s hs := (canon_spec h s hs).return_pc
  running s hs _ := (canon_spec h s hs).running
  correct P s fuel hs live hp hf := by
    have e : run P fuel s = run P fuel (revive s) := by rw [revive_of_live live]
    rw [e]
    exact (canon_spec h s hs).correct P fuel hp hf

theorem canon_bound {pre : Memory → Prop} {K : ℕ} (h : Halts ctl code pre K) (s : State) :
    (canon h).bound s = K := rfl

theorem canon_law {pre : Memory → Prop} {K : ℕ} (h : Halts ctl code pre K) (s : State)
    (hs : pre s.mem) (hl : StopsAt ctl code (revive s) law) : (canon h).law s = law :=
  StopsAt.unique ⟨K, canon_spec h s hs⟩ hl

end LinftySVP.Layered.Main.Impl.Compose
