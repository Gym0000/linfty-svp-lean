import LinftySVP.Layered.Loop
import LinftySVP.Layered.Model

/-! The functional law is independent of placement. The charged worst case is
conditioned on the decoded result, and prefixes use the placed caller program. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning
variable {α β γ : Type*} {ctl r L : ℕ} {a b : Stmt} {p q : Memory → Prop} {e : Envelope}

structure Refines (c : Returning ctl a p) (P : α → HProp) (Q : β → HProp)
    (decode : Memory → β) (model : α → Comp β) (unit limit : ℕ) (env : Envelope) : Prop where
  valid : ∀ x m, holds (P x) m → p m
  unique : ∀ y m, holds (Q y) m → decode m = y
  represents : ∀ x s F, holds (P x ∗ F) s.mem → ∀ z ∈ (c.law s).support,
    holds (Q (decode z.2.mem) ∗ F) z.2.mem
  distribution : ∀ x s F, holds (P x ∗ F) s.mem →
    (c.law s).map (fun z => decode z.2.mem) = (model x).value
  time : ∀ x s F, holds (P x ∗ F) s.mem → s.halted = false → s.pc + a.size ≤ limit →
    ∀ z ∈ (c.law s).support, ∀ K,
      (∀ k, (decode z.2.mem,k) ∈ (model x).dist.support → k ≤ K) → z.2.time ≤ s.time + unit*K
  «prefix» : ∀ x, FragmentPrefix c (P x) limit env

namespace Refines
variable {ca : Returning ctl a p} {cb : Returning ctl b q}
variable {P : α → HProp} {M : β → HProp} {Q : γ → HProp}
variable {dm : Memory → β} {dq : Memory → γ} {f : α → Comp β} {g : β → Comp γ} {U : ℕ}

theorem supported (h : Refines ca P M dm f U L e) (x s F) (hs : holds (P x ∗ F) s.mem)
    (z) (hz : z ∈ (ca.law s).support) : dm z.2.mem ∈ (f x).value.support := by
  rw [← h.distribution x s F hs]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩

theorem seq (next : Next ca cb) (ha : Refines ca P M dm f U L e)
    (hb : Refines cb M Q dq g U L e) :
    Refines next.exec P Q dq (fun x => (f x).bind g) U L e := by
  refine ⟨ha.valid, hb.unique, ?_, ?_, ?_, ?_⟩
  · intro x s F hs z hz
    obtain ⟨u,hu,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hb.represents _ u.2 F (ha.represents x s F hs u hu) v hv
  · intro x s F hs
    change ((ca.law s).bind _).map _ = _
    rw [Comp.value_bind, ← ha.distribution x s F hs, PMF.bind_map, PMF.map_bind]
    apply bind_congr_support
    intro u hu
    simpa only [PMF.map_comp, Function.comp_def] using
      hb.distribution (dm u.2.mem) u.2 F (ha.represents x s F hs u hu)
  · intro x s F hs live place z hz K bound
    obtain ⟨u,hu,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have mid := ha.represents x s F hs u hu
    obtain ⟨i,j,bi,bj,ij⟩ := Comp.bind_output_costs (f x) g
      (ha.supported x s F hs u hu) (hb.supported _ u.2 F mid v hv) bound
    have entry := ha.valid x _ (holds_left hs)
    have pc := ca.return_pc s entry u hu
    change s.pc + (a.size+b.size) ≤ L at place
    have first := ha.time x s F hs live (by omega) u hu i bi
    have second := hb.time _ u.2 F mid (ca.running s entry live u hu) (by omega) v hv j bj
    have sum := Nat.mul_le_mul_left U ij
    rw [Nat.mul_add] at sum
    dsimp only; omega
  · intro x prog s F hs live placed place cells width hc hw
    change s.pc + (a.size+b.size) ≤ L at place
    apply Continues.bind (ha.prefix x prog s F hs live placed.first (by omega) cells width hc hw)
    intro u hu
    have entry := ha.valid x _ (holds_left hs)
    have pc := ca.return_pc s entry u hu
    exact hb.prefix _ prog u.2 F (ha.represents x s F hs u hu) (ca.running s entry live u hu)
      (by simpa only [pc] using placed.second) (by omega) cells width hc hw

theorem call (h : Refines ca P M dm f U L e) (F : HProp) :
    Refines ca (fun x => P x ∗ F) (fun y => M y ∗ F) dm f U L e := by
  refine ⟨fun x m hm => h.valid x m (holds_left hm), fun y m hm => h.unique y m (holds_left hm),
    ?_, ?_, ?_, ?_⟩
  · intro x s R hs z hz
    rw [sep_assoc] at hs ⊢
    exact h.represents x s (F ∗ R) hs z hz
  · intro x s R hs
    exact h.distribution x s (F ∗ R) (by rwa [← sep_assoc])
  · intro x s R hs
    exact h.time x s (F ∗ R) (by rwa [← sep_assoc])
  · intro x prog s R hs
    exact h.prefix x prog s (F ∗ R) (by rwa [← sep_assoc])

private theorem map_on_support {α β : Type*} (d : PMF α) {f g : α → β}
    (eqn : ∀ x ∈ d.support, f x = g x) : d.map f = d.map g :=
  bind_congr_support d _ _ fun x hx => congrArg PMF.pure (eqn x hx)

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

private theorem body_successors {body : Stmt} {c : Returning ctl body (fun _ => True)}
    {C : CountInvariant α} {step : α → Comp α} (hb : Refines c
      (fun x => guarded (C.rep x) r true) C.rep C.decode step U L e) (x : α) :
    FramedPost c (guarded (C.rep x) r true) (C.successors (fun x y => y ∈ (step x).value.support) x) := by
  intro s F hs z hz
  have hy := hb.supported x s F hs z hz
  exact holds_mono (sep_mono (fun h hrep => ⟨C.decode z.2.mem,hy,hrep⟩ : C.rep (C.decode z.2.mem) ⊢ₕ
    C.successors (fun x y => y ∈ (step x).value.support) x) (fun _ h => h)) (hb.represents x s F hs z hz)

def whileCount {body : Stmt} {n K : ℕ} (c : BoundedBody ctl body K) (C : CountInvariant α)
    (ok : C.Valid ctl r n) (step : α → Comp α)
    (decreases : ∀ x, C.guard x = true → ∀ y ∈ (step x).value.support, C.count y < C.count x)
    (hb : Refines c.val (fun x => guarded (C.rep x) r true) C.rep C.decode step U L e) :
    Returning ctl (.whilePos r body) C.entry :=
  C.returning c ok decreases (body_successors hb)

theorem whileCount_spec {body : Stmt} {n K A W : ℕ} (c : BoundedBody ctl body K) (C : CountInvariant α)
    (ok : C.Valid ctl r n) (step : α → Comp α)
    (decreases : ∀ x, C.guard x = true → ∀ y ∈ (step x).value.support, C.count y < C.count x)
    (hb : Refines c.val (fun x => guarded (C.rep x) r true) C.rep C.decode step (price A W) L e)
    (bounds : ∀ x, BranchPrice (C.rep x) ctl r L A W e) :
    Refines (whileCount c C ok step decreases hb) C.rep (fun x => guarded (C.rep x) r false)
      C.decode (Comp.loop C.guard step 3 3 n) (price A W) L e := by
  let cb := c.val.strengthen (pre' := fun m => C.entry m ∧ 0 < m r) (fun _ _ => trivial)
  let contract (s : State) (law : PMF (ℕ × State)) (model : Comp α) : Prop :=
    law.map (fun z => C.decode z.2.mem) = model.value ∧
    ∀ z ∈ law.support, ∀ k, (∀ j, (C.decode z.2.mem,j) ∈ model.dist.support → j ≤ k) →
      s.pc + body.size + 5 ≤ L → z.2.time ≤ s.time + price A W*k
  have exit_rule (x : α) (s : State) (F : HProp) (hs : holds (C.rep x ∗ F) s.mem)
      (off : C.guard x = false) :
      contract s (PMF.pure (3,loopExit ctl r body s)) (Comp.pay 3 (Comp.pure x)) := by
    have out := C.exit_rep (body := body) ok hs off
    have obs := ok.unique x _ (holds_mono (fun _ h => h.1) (holds_left out))
    constructor
    · simp only [PMF.pure_map,Comp.value_pay,Comp.value_pure,obs]
    · intro z hz k bound place
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      have enough := bound 3 (by simp [obs])
      exact (C.exit_time (bounds x) (holds_left hs) place).trans
        (Nat.add_le_add_left (by simpa only [Nat.mul_comm 3 _] using Nat.mul_le_mul_left (price A W) enough) _)
  have iterate (j : ℕ) (x : α) (s : State) (F : HProp) (hs : holds (C.rep x ∗ F) s.mem)
      (enough : C.count x ≤ j) :
      contract s (Returning.whileLaw cb j s) (Comp.loop C.guard step 3 3 j x) := by
    induction j generalizing x s with
    | zero => exact exit_rule x s F hs (C.zero_guard ok enough)
    | succ j ih =>
      have test := guard_of_holds (ok.test x) (holds_left hs)
      by_cases pos : 0 < s.mem r
      · have on : C.guard x = true := by simpa [pos] using test.symm
        let t := Returning.loopTest r s
        have input : holds (guarded (C.rep x) r true ∗ F) t.mem := by
          simpa only [t,Returning.loopTest_mem,on] using C.framed_guard ok hs
        let rest := Comp.loop C.guard step 3 3 j
        have recur (u : ℕ × State) (hu : u ∈ (c.val.law t).support) :=
          ih (C.decode u.2.mem) (Returning.loopReturn ctl s u.2)
            (holds_transfer (ok.transfer _) (hb.represents x t F input u hu))
            (by have := decreases x on _ (hb.supported x t F input u hu); omega)
        rw [Returning.whileLaw,ite_eq_left pos,Comp.loop,ite_eq_left on]
        constructor
        · rw [Comp.value_pay,Comp.value_bind,← hb.distribution x t F input,PMF.map_bind,PMF.bind_map]
          apply bind_congr_support
          intro u hu
          simpa only [PMF.map_comp,Function.comp_def] using (recur u hu).1
        · intro z hz k bound place
          obtain ⟨u,hu,hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
          obtain ⟨last,hlast,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
          have first := hb.supported x t F input u hu
          have final : C.decode last.2.mem ∈ (rest (C.decode u.2.mem)).value.support := by
            rw [show (rest (C.decode u.2.mem)).value = _ from (recur u hu).1.symm]
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨last,hlast,rfl⟩
          have output : C.decode last.2.mem ∈ ((step x).bind rest).value.support := by
            rw [Comp.value_bind]
            exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,first,final⟩
          obtain ⟨overhead,budget⟩ := pay_budget output bound
          obtain ⟨i₁,i₂,b₁,b₂,sum⟩ := Comp.bind_output_costs (step x) rest first final budget
          have pc : t.pc = s.pc+3 := by simp [t,Returning.loopTest,testState_pc,pos]
          have testCost : t.time ≤ s.time+price A W := (bounds x).test_time (holds_left hs) (by omega)
          have bodyCost := hb.time x t F input rfl (by omega) u hu i₁ b₁
          have back : (Returning.loopReturn ctl s u.2).time ≤ u.2.time+2*price A W :=
            (bounds x).transfer_time (holds_left hs) _ (by omega)
          have restCost := (recur u hu).2 last hlast i₂ b₂ (by simpa only [Returning.loopReturn_pc] using place)
          have total := pay_total (price A W) overhead
          have parts := Nat.mul_le_mul_left (price A W) sum
          rw [Nat.mul_add] at parts
          dsimp only; omega
      · have off : C.guard x = false := by simpa [pos] using test.symm
        simpa only [Returning.whileLaw,ite_eq_right pos,Comp.loop,off,Bool.false_eq_true,ite_false] using
          exit_rule x s F hs off
  refine ⟨fun x m hm => ⟨x,hm⟩, ?_, ?_, ?_, ?_, C.returning_prefix c ok decreases
    (body_successors hb) hb.prefix bounds⟩
  · intro x m hm
    exact ok.unique x m (holds_mono (fun _ h => h.1) hm)
  · intro x s F hs z hz
    obtain ⟨y,out⟩ := C.whileLaw_post c ok decreases (body_successors hb) n x s F hs (ok.bounded x) z hz
    rwa [ok.unique y _ (holds_mono (fun _ h => h.1) (holds_left out))]
  · intro x s F hs
    exact (iterate n x s F hs (ok.bounded x)).1
  · intro x s F hs _ place z hz k bound
    exact (iterate n x s F hs (ok.bounded x)).2 z hz k bound
      (by change s.pc+(body.size+5) ≤ L at place; omega)

theorem ofTriple (fn : α → β) (k : ℕ) (det : ∀ x, Triple ca (P x) (M (fn x)) (U*k) L e)
    (decodes : ∀ y m, holds (M y) m → dm m = y) :
    Refines ca P M dm (fun x => Comp.pay k (Comp.pure (fn x))) U L e := by
  have obs x s F (hs : holds (P x ∗ F) s.mem) z (hz : z ∈ (ca.law s).support) :=
    decodes _ _ (holds_left ((det x).post s F hs z hz))
  refine ⟨fun x => (det x).valid,decodes,?_,?_,?_,fun x => (det x).prefix⟩
  · intro x s F hs z hz
    rw [obs x s F hs z hz]
    exact (det x).post s F hs z hz
  · intro x s F hs
    simp only [Comp.value_pay,Comp.value_pure]
    exact (map_on_support (ca.law s) (g := Function.const _ (fn x)) (obs x s F hs)).trans (PMF.map_const _ _)
  · intro x s F hs live place z hz K bound
    have le := bound k (by simp [obs x s F hs z hz])
    exact ((det x).time s F hs live place z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_left U le) _)

theorem coin (ctl d L : ℕ) (hd : d < e.cells) : Refines (Returning.atom ctl (.fairBit d))
    (fun old : ℤ => d ↦ₕ old) (fun b : Bool => d ↦ₕ (if b then 1 else 0))
    (fun m => decide (m d = 1)) (fun _ => Comp.coin) (1+addressBits d) L e := by
  have bit (m : Memory) (b : Bool) : decide (Op.eval m b (.fairBit d) d = 1) = b := by
    cases b <;> simp [Op.eval]
  refine ⟨fun _ _ _ => trivial,?_,?_,?_,?_,fun old => (Triple.fairBit ctl d L old hd).prefix⟩
  · intro b m h
    rw [point_value h]
    cases b <;> decide
  · intro old s F hs z hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    change holds ((d ↦ₕ (if decide (Op.eval s.mem b (.fairBit d) d = 1) then 1 else 0)) ∗ F) _
    rw [bit]
    exact write_point hs _
  · intro old s F hs
    simp only [Returning.atom,eventStep,Comp.value,Comp.coin,PMF.map_comp,Function.comp_def]
    exact congrArg (fun f => FasterSVP.RAM.coin.map f) (funext (bit s.mem))
  · intro old s F hs live place z hz K bound
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    have le := bound 1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨b,hb,Prod.ext (bit s.mem b).symm rfl⟩)
    change s.time + (1+addressBits d) ≤ s.time + (1+addressBits d)*K
    exact Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1+addressBits d) le) _

theorem tripleAt (h : Refines ca P M dm f U L e) (x : α) (y : β) (K : ℕ)
    (output : (f x).value = PMF.pure y) (ops : (f x).OpsLe K) :
    Triple ca (P x) (M y) (U*K) L e := by
  refine ⟨h.valid x, ?_, ?_, h.prefix x⟩
  · intro s F hs z hz
    have obs := h.supported x s F hs z hz
    rw [output, PMF.mem_support_pure_iff] at obs
    exact obs ▸ h.represents x s F hs z hz
  · intro s F hs live place z hz
    exact h.time x s F hs live place z hz K fun k hk => ops (_,k) hk

/-- The input tail is required precisely for the compiler's physical initial-range field.
The prefix and all observable execution results apply to every caller frame. -/
theorem run (h : Refines ca P M dm f U L e) (x : α) (s : State) (F : HProp) (fuel K : ℕ)
    (hs : holds (P x ∗ F) s.mem) (pc : s.pc = 0) (live : s.halted = false)
    (place : a.size ≤ L) (enough : ca.bound s + 1 ≤ fuel) (ops : (f x).OpsLe K) :
    let prog := compileWith ctl a
    let law := Algorithm.run prog fuel s
    law.map (fun t => dm t.mem) = (f x).value ∧ LinkedBounds.PrefixBounds prog s fuel e.cells e.width ∧
      (Dense s.mem e.cells → WordRAM.Compiler.SourceBounds prog (WordRAM.Source.normalize prog s)
        fuel e.cells e.width) ∧ ∀ t ∈ law.support,
      t.halted = true ∧ holds (M (dm t.mem) ∗ F) t.mem ∧
      t.time ≤ s.time + (U*K+1) ∧ t.peak ≤ max s.peak (space s.mem + 2*(U*K+1)) := by
  have entry := h.valid x _ (holds_left hs)
  have pref := standalone_prefix (h.prefix x) s hs entry pc live place fuel
  refine ⟨(ca.outputLaw dm s fuel entry pc live enough).trans (h.distribution x s F hs),
    pref, sourceBounds_of_dense pref, ?_⟩
  intro t ht
  have peak := Proc.run_peak_le_max_initial _ _ _ _ ht
  rw [ca.run_compile s fuel entry pc live enough] at ht
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  have time := h.time x s F hs live (by simpa [pc] using place) z hz K (fun k hk => ops (_,k) hk)
  refine ⟨rfl, h.represents x s F hs z hz, ?_, ?_⟩
  · rw [Returning.finish_time]; omega
  · apply peak.trans; apply max_le_max_left
    rw [Returning.finish_time]; omega

theorem model_congr (h : Refines ca P M dm f U L e) {g : α → Comp β}
    (eqn : ∀ x m, holds (P x) m → f x = g x) : Refines ca P M dm g U L e := by
  refine ⟨h.valid,h.unique,h.represents,?_,?_,h.prefix⟩
  · intro x s F hs
    rw [← eqn x s.mem (holds_left hs)]
    exact h.distribution x s F hs
  · intro x s F hs
    rw [← eqn x s.mem (holds_left hs)]
    exact h.time x s F hs

end Refines

namespace LoopBlock
variable {V : Type} {x : LoopBlock V} {bank : Named.Allocation V} {base n A W : ℕ}
variable {P : α → HProp} {C : CountInvariant β} {Q : γ → HProp} {decode : Memory → γ}
variable {enter : α → Comp β} {advance : β → Comp β} {leave : β → Comp γ}

/-- Contracts at the three actual instruction boundaries of a loop block. -/
structure Stages (x : LoopBlock V) (bank : Named.Allocation V) (base n A W L : ℕ)
    (env : Envelope) (P : α → HProp) (C : CountInvariant β) (Q : γ → HProp) (decode : Memory → γ)
    (enter : α → Comp β) (advance : β → Comp β) (leave : β → Comp γ) : Prop where
  counter : C.Valid (bank.limit base) (bank.address base x.guard) n
  prices : ∀ i, BranchPrice (C.rep i) (bank.limit base) (bank.address base x.guard) L A W env
  decreases : ∀ i, C.guard i = true → ∀ j ∈ (advance i).value.support, C.count j < C.count i
  head : Refines (x.headCall bank base) P C.rep C.decode enter (price A W) L env
  body : Refines (x.bodyCall bank base) (fun i => guarded (C.rep i) (bank.address base x.guard) true)
    C.rep C.decode advance (price A W) L env
  tail : Refines (x.tailCall bank base) (fun i => guarded (C.rep i) (bank.address base x.guard) false)
    Q decode leave (price A W) L env

variable (h : x.Stages bank base n A W L e P C Q decode enter advance leave)
private abbrev headFromInput (x : LoopBlock V) (bank : Named.Allocation V) (base : ℕ) (P : α → HProp) :=
  (x.headCall bank base).strengthen (pre' := fun m => ∃ i, holds (P i) m) (fun _ _ => trivial)

private def toLoop : Next (headFromInput x bank base P)
    (Refines.whileCount (blockCert bank base x.body) C h.counter advance h.decreases h.body) where
  bound _ := n*(x.body.length+3)+3
  valid s hs z hz := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨_, by simpa using h.head.represents i s emp (by simpa using hi) z hz⟩
  bounded _ _ _ _ := le_rfl

def prefixExec : Returning (bank.limit base) (x.prefixText.lower bank base) (fun m => ∃ i, holds (P i) m) :=
  (toLoop h).exec

private def toTail : Next (prefixExec h) (x.tailCall bank base) where
  bound _ := x.after.length
  valid _ _ _ _ := trivial
  bounded _ _ z _ := (blockCert bank base x.after).property z.2

def exec : Returning (bank.limit base) (x.text.lower bank base) (fun m => ∃ i, holds (P i) m) :=
  (toTail h).exec

theorem exec_bound (s : State) : (exec h).bound s ≤ x.steps n := by
  change (x.headCall bank base).bound s + (n*(x.body.length+3)+3) + x.after.length ≤
    x.before.length + (n*(x.body.length+3)+3+x.after.length)
  have bound : (x.headCall bank base).bound s ≤ x.before.length := (blockCert bank base x.before).property s
  omega

theorem prefixRefines : Refines (prefixExec h) P (fun i => guarded (C.rep i) (bank.address base x.guard) false)
    C.decode (fun i => (enter i).bind (Comp.loop C.guard advance 3 3 n)) (price A W) L e := by
  have head : Refines (headFromInput x bank base P) P C.rep C.decode enter (price A W) L e :=
    ⟨fun i m hi => ⟨i,hi⟩,h.head.unique,h.head.represents,h.head.distribution,h.head.time,h.head.prefix⟩
  exact Refines.seq (toLoop h) head
    (Refines.whileCount_spec (blockCert bank base x.body) C h.counter advance h.decreases h.body h.prices)

theorem refines : Refines (exec h) P Q decode
    (fun i => ((enter i).bind (Comp.loop C.guard advance 3 3 n)).bind leave) (price A W) L e :=
  Refines.seq (toTail h) (prefixRefines h) h.tail

end LoopBlock
end LinftySVP.Layered
