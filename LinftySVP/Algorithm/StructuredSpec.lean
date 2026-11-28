import LinftySVP.Algorithm.Structured

/-!
# Returning contracts and probabilistic calls

`Returning` records a stopping distribution of `(number of instructions, state)`.
Its continuation equation holds in arbitrary caller text and memory, and for
every larger fuel. Consequently branches with different running times compose
without executing the caller prematurely. `pre` is a memory assertion; program
placement, control addresses and the final halt are supplied by this module.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured

/-- Equality of continuations is needed only on outcomes with positive mass. -/
theorem bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

/-- A composable, possibly random, returning fragment. Bounds are metadata;
every effect still comes from the fixed closed `Stmt` instruction text. -/
structure Returning (control : ℕ) (code : Stmt) (pre : Memory → Prop) where
  law : State → PMF (ℕ × State)
  bound : State → ℕ
  within : ∀ s, pre s.mem → ∀ z ∈ (law s).support, z.1 ≤ bound s
  return_pc : ∀ s, pre s.mem → ∀ z ∈ (law s).support, z.2.pc = s.pc + code.size
  running : ∀ s, pre s.mem → s.halted = false →
    ∀ z ∈ (law s).support, z.2.halted = false
  correct : ∀ P s fuel, pre s.mem → s.halted = false →
    At P s.pc (fragment control code s.pc) → bound s ≤ fuel →
    run P fuel s = (law s).bind (fun z => run P (fuel - z.1) z.2)

namespace Returning

/-- Restrict the caller's assumptions without changing the executable or law. -/
def strengthen {control : ℕ} {code : Stmt} {pre pre' : Memory → Prop}
    (c : Returning control code pre) (h : ∀ m, pre' m → pre m) :
    Returning control code pre' where
  law := c.law
  bound := c.bound
  within s hs := c.within s (h s.mem hs)
  return_pc s hs := c.return_pc s (h s.mem hs)
  running s hs := c.running s (h s.mem hs)
  correct P s fuel hs := c.correct P s fuel (h s.mem hs)

/-- Existing deterministic certificates are ordinary returning calls. -/
def ofDeterministic {control : ℕ} {code : Stmt} (c : Deterministic control code)
    (pre : Memory → Prop := fun _ => True) : Returning control code pre where
  law s := PMF.pure (c.steps s, c.result s)
  bound := c.steps
  within s _ z hz := by simpa using (PMF.mem_support_pure_iff _ _).mp hz ▸ le_refl (c.steps s)
  return_pc s _ z hz := by
    have hz := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    exact c.result_pc s
  running s _ hr z hz := by
    have hz := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    exact c.result_running s hr
  correct P s fuel _ hs hp hf := by
    rw [show fuel = c.steps s + (fuel - c.steps s) by omega, run_add,
      c.correct P s hs hp, PMF.pure_bind]
    simp

/-- Empty returning code, with no fictitious charge. -/
def skip (control : ℕ) (pre : Memory → Prop := fun _ => True) :
    Returning control .skip pre := ofDeterministic (Deterministic.skip control) pre

/-- Every closed primitive, including an independent fair bit, has the same
caller-independent interface. -/
def atom (control : ℕ) (op : Op) (pre : Memory → Prop := fun _ => True) :
    Returning control (.atom op) pre where
  law s := (eventStep (.op op) s).map (fun t => (1, t))
  bound _ := 1
  within s _ z hz := by
    obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact le_rfl
  return_pc s _ z hz := by
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    cases op <;> simp only [eventStep] at ht
    all_goals first
    | obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht; rfl
    | have ht := (PMF.mem_support_pure_iff _ _).mp ht; subst t; rfl
  running s _ _ z hz := by
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    cases op <;> simp only [eventStep] at ht
    all_goals first
    | obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht; rfl
    | have ht := (PMF.mem_support_pure_iff _ _).mp ht; subst t; rfl
  correct P s fuel _ hs hp hf := by
    rw [show fuel = 1 + (fuel - 1) by omega, run_add, run_atom P control op s hs hp]
    simp only [PMF.bind_map, Function.comp_def]
    congr 1
    funext t
    congr 1 <;> omega

/-- Sequential standard calls. `secondBound` bounds the callee over the first
call's supported returns; it is not a bound on arbitrary unreachable memory. -/
def seq {control : ℕ} {a b : Stmt} {pre mid : Memory → Prop}
    (ca : Returning control a pre) (cb : Returning control b mid)
    (hmid : ∀ s, pre s.mem → ∀ z ∈ (ca.law s).support, mid z.2.mem)
    (secondBound : State → ℕ)
    (hbound : ∀ s, pre s.mem → ∀ z ∈ (ca.law s).support,
      cb.bound z.2 ≤ secondBound s) : Returning control (.seq a b) pre where
  law s := (ca.law s).bind fun x => (cb.law x.2).map fun y => (x.1 + y.1, y.2)
  bound s := ca.bound s + secondBound s
  within s hs z hz := by
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have ha := ca.within s hs x hx
    have hb := cb.within x.2 (hmid s hs x hx) y hy
    have hc := hbound s hs x hx
    dsimp only
    omega
  return_pc s hs z hz := by
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [cb.return_pc x.2 (hmid s hs x hx) y hy, ca.return_pc s hs x hx]
    simp [Stmt.size, Nat.add_assoc]
  running s hs hr z hz := by
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact cb.running x.2 (hmid s hs x hx) (ca.running s hs hr x hx) y hy
  correct P s fuel hs hr hp hf := by
    rw [ca.correct P s fuel hs hr hp.first (by omega), PMF.bind_bind]
    apply bind_congr_support
    intro x hx
    have hxb := ca.within s hs x hx
    have hyb := hbound s hs x hx
    rw [cb.correct P x.2 (fuel - x.1) (hmid s hs x hx) (ca.running s hs hr x hx)
      (by simpa only [ca.return_pc s hs x hx] using hp.second) (by omega),
      PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    congr 1 <;> omega

/-- Central layout lemma for both deterministic and random branch calls. -/
theorem if_parts {P : Program} {control condition entry : ℕ} {yes no : Stmt}
    (hcode : At P entry (fragment control (.ifPos condition yes no) entry)) :
    P[entry]? = some (.jmpPos condition (entry + no.size + 3)) ∧
    At P (entry + 1) (fragment control no (entry + 1)) ∧
    At P (entry + 1 + no.size)
      [.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] ∧
    At P (entry + no.size + 3) (fragment control yes (entry + no.size + 3)) := by
  have hp : At P entry
      (([.jmpPos condition (entry + no.size + 3)] ++ fragment control no (entry + 1)) ++
        ([.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] ++
          fragment control yes (entry + no.size + 3))) := by
    simpa only [fragment_ifPos, List.append_assoc] using hcode
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hp.left.left 0 (by simp)
  · simpa using hp.left.right
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp.right.left
  · have hh := hp.right.right
    have he : entry + (([.jmpPos condition (entry + no.size + 3)] : Program) ++
        fragment control no (entry + 1)).length +
          ([.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] :
            Program).length = entry + no.size + 3 := by simp; omega
    simpa only [he] using hh

/-- Run-time positive branching. Only the branch's memory assertion is passed
to its callee; its test, transfer and differing instruction counts are hidden. -/
def ifPos {control condition : ℕ} {yes no : Stmt} {pre : Memory → Prop}
    (cy : Returning control yes (fun m => pre m ∧ 0 < m condition))
    (cn : Returning control no (fun m => pre m ∧ ¬0 < m condition)) :
    Returning control (.ifPos condition yes no) pre where
  law s :=
    let u := testState condition (s.pc + no.size + 3) s
    if 0 < s.mem condition then (cy.law u).map fun z => (1 + z.1, z.2)
    else (cn.law u).map fun z =>
      (3 + z.1, transfer control (s.pc + no.size + 3 + yes.size) z.2)
  bound s :=
    let u := testState condition (s.pc + no.size + 3) s
    if 0 < s.mem condition then 1 + cy.bound u else 3 + cn.bound u
  within s hs z hz := by
    dsimp only at hz ⊢
    split_ifs at hz ⊢ with hp
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hh := cy.within (testState condition (s.pc + no.size + 3) s) ⟨hs, hp⟩ x hx
      dsimp only
      omega
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hh := cn.within (testState condition (s.pc + no.size + 3) s) ⟨hs, hp⟩ x hx
      dsimp only
      omega
  return_pc s hs z hz := by
    dsimp only at hz
    split_ifs at hz with hp
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      rw [cy.return_pc (testState condition (s.pc + no.size + 3) s) ⟨hs, hp⟩ x hx,
        testState_pc, ite_eq_left hp]
      simp [Stmt.size]
      omega
    · obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      simp [Stmt.size]
      omega
  running s hs _ z hz := by
    dsimp only at hz
    split_ifs at hz with hp
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact cy.running (testState condition (s.pc + no.size + 3) s) ⟨hs, hp⟩ rfl x hx
    · obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      rfl
  correct P s fuel hs hr hcode hf := by
    let u := testState condition (s.pc + no.size + 3) s
    obtain ⟨hhead, hno, htransfer, hyes⟩ := if_parts hcode
    have hfirst : run P 1 s = PMF.pure u := by
      rw [run_one]
      exact step_deterministic P s _ hr hhead (by intro h; cases h)
        (by intro a h; cases h)
    dsimp only at hf ⊢
    by_cases hp : 0 < s.mem condition
    · rw [ite_eq_left hp] at hf ⊢
      change 1 + cy.bound u ≤ fuel at hf
      have hupc : u.pc = s.pc + no.size + 3 := by simp [u, testState_pc, hp]
      rw [show fuel = 1 + (fuel - 1) by omega, run_add, hfirst, PMF.pure_bind,
        cy.correct P u (fuel - 1) ⟨hs, hp⟩ rfl
          (by simpa only [hupc] using hyes) (by omega), PMF.bind_map]
      congr 1
      funext x
      simp only [Function.comp_def]
      congr 1 <;> omega
    · rw [ite_eq_right hp] at hf ⊢
      change 3 + cn.bound u ≤ fuel at hf
      have hupc : u.pc = s.pc + 1 := by simp [u, testState_pc, hp]
      rw [show fuel = 1 + (fuel - 1) by omega, run_add, hfirst, PMF.pure_bind,
        cn.correct P u (fuel - 1) ⟨hs, hp⟩ rfl
          (by simpa only [hupc] using hno) (by omega), PMF.bind_map]
      apply bind_congr_support
      intro x hx
      have hb := cn.within u ⟨hs, hp⟩ x hx
      have hxpc := cn.return_pc u ⟨hs, hp⟩ x hx
      have hxrun := cn.running u ⟨hs, hp⟩ rfl x hx
      change run P (fuel - 1 - x.1) x.2 = _
      rw [show fuel - 1 - x.1 =
          2 + (fuel - (3 + x.1)) by omega, run_add,
        run_transfer P control (s.pc + no.size + 3 + yes.size) x.2 hxrun
          (by simpa only [hxpc, hupc] using htransfer), PMF.pure_bind]
      simp only [Function.comp_def]
      congr 1 <;> omega

/-- The loop's charged test state, with its placement hidden from callers. -/
def loopTest (condition : ℕ) (s : State) : State :=
  testState condition (s.pc + 3) s

@[simp] theorem loopTest_mem (condition : ℕ) (s : State) :
    (loopTest condition s).mem = s.mem := rfl

/-- The charged back-edge state after a body returns. -/
def loopReturn (control : ℕ) (s t : State) : State := transfer control s.pc t

@[simp] theorem loopReturn_mem (control : ℕ) (s t : State) :
    (loopReturn control s t).mem = t.mem.update control 1 := rfl

@[simp] theorem loopReturn_pc (control : ℕ) (s t : State) :
    (loopReturn control s t).pc = s.pc := transfer_pc _ _ _

/-- Bounded stopping law of a runtime loop, including every charged header,
back-edge and exit. The bound is a proof parameter, never unrolled code. -/
def whileLaw {control condition : ℕ} {body : Stmt} {invariant : Memory → Prop}
    (cb : Returning control body (fun m => invariant m ∧ 0 < m condition)) :
    ℕ → State → PMF (ℕ × State)
  | 0, s => PMF.pure (3, loopExit control condition body s)
  | n + 1, s => if 0 < s.mem condition then
      (cb.law (loopTest condition s)).bind fun x =>
        (whileLaw cb n (loopReturn control s x.2)).map fun y =>
          (x.1 + 3 + y.1, y.2)
    else PMF.pure (3, loopExit control condition body s)

theorem whileLaw_valid {control condition : ℕ} {body : Stmt} {invariant : Memory → Prop}
    (cb : Returning control body (fun m => invariant m ∧ 0 < m condition))
    (rank : Memory → ℕ) (K : ℕ)
    (hpreserve : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        invariant (loopReturn control s z.2).mem)
    (hdecrease : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        rank (loopReturn control s z.2).mem < rank s.mem)
    (hK : ∀ s, invariant s.mem → 0 < s.mem condition →
      cb.bound (loopTest condition s) ≤ K)
    (n : ℕ) (s : State) (hs : invariant s.mem) (hn : rank s.mem ≤ n)
    (z : ℕ × State) (hz : z ∈ (whileLaw cb n s).support) :
    z.1 ≤ n * (K + 3) + 3 ∧
      z.2.pc = s.pc + body.size + 5 ∧ z.2.halted = false := by
  induction n generalizing s z with
  | zero =>
    have he := (PMF.mem_support_pure_iff _ _).mp hz
    subst z
    simp [loopExit]
  | succ n ih =>
    simp only [whileLaw] at hz
    split_ifs at hz with hp
    · obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hxn := hdecrease s hs hp x hx
      have hi := ih (loopReturn control s x.2) (hpreserve s hs hp x hx)
        (by omega) y hy
      have hxb := cb.within (loopTest condition s) ⟨hs, hp⟩ x hx
      have hkb := hK s hs hp
      dsimp only
      refine ⟨?_, ?_, hi.2.2⟩
      · nlinarith [hi.1]
      · simpa using hi.2.1
    · have he := (PMF.mem_support_pure_iff _ _).mp hz
      subst z
      refine ⟨by omega, ?_, rfl⟩
      simp [loopExit]

/-- Machine bridge for the stopping law. Its induction is centralized; no
consumer unfolds a machine step or resolves a loop instruction address. -/
theorem whileLaw_correct {control condition : ℕ} {body : Stmt} {invariant : Memory → Prop}
    (cb : Returning control body (fun m => invariant m ∧ 0 < m condition))
    (rank : Memory → ℕ) (K : ℕ)
    (hpositive : ∀ m, invariant m → (0 < m condition ↔ 0 < rank m))
    (hpreserve : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        invariant (loopReturn control s z.2).mem)
    (hdecrease : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        rank (loopReturn control s z.2).mem < rank s.mem)
    (hK : ∀ s, invariant s.mem → 0 < s.mem condition →
      cb.bound (loopTest condition s) ≤ K)
    (n : ℕ) (P : Program) (s : State) (fuel : ℕ)
    (hs : invariant s.mem) (hn : rank s.mem ≤ n) (hr : s.halted = false)
    (hc : At P s.pc (fragment control (.whilePos condition body) s.pc))
    (hf : n * (K + 3) + 3 ≤ fuel) :
    run P fuel s = (whileLaw cb n s).bind fun z => run P (fuel - z.1) z.2 := by
  induction n generalizing s fuel with
  | zero =>
    have hp : ¬0 < s.mem condition := by
      intro hp
      have := (hpositive s.mem hs).mp hp
      omega
    rw [show fuel = 3 + (fuel - 3) by simp at hf; omega, run_add,
      run_while_false P control condition body s hr hc hp]
    simp [whileLaw]
  | succ n ih =>
    simp only [Nat.add_mul, Nat.one_mul] at hf
    by_cases hp : 0 < s.mem condition
    · obtain ⟨hhead, _, hbody, hback⟩ := hc.whileParts
      have htest : run P 1 s = PMF.pure (loopTest condition s) := by
        rw [run_one]
        exact step_deterministic P s _ hr hhead (by intro h; cases h)
          (by intro a h; cases h)
      have htestpc : (loopTest condition s).pc = s.pc + 3 := by
        simp [loopTest, testState_pc, hp]
      have hb := hK s hs hp
      rw [show fuel = 1 + (fuel - 1) by omega, run_add, htest, PMF.pure_bind,
        cb.correct P (loopTest condition s) (fuel - 1) ⟨hs, hp⟩ rfl
          (by simpa only [htestpc] using hbody) (by omega)]
      simp only [whileLaw, hp, ↓reduceIte, PMF.bind_bind, PMF.bind_map]
      apply bind_congr_support
      intro x hx
      have hxb := cb.within (loopTest condition s) ⟨hs, hp⟩ x hx
      have hxpc := cb.return_pc (loopTest condition s) ⟨hs, hp⟩ x hx
      have hxrun := cb.running (loopTest condition s) ⟨hs, hp⟩ rfl x hx
      have hd := hdecrease s hs hp x hx
      rw [show fuel - 1 - x.1 = 2 + (fuel - (x.1 + 3)) by omega,
        run_add, run_transfer P control s.pc x.2 hxrun
          (by simpa only [hxpc, htestpc] using hback), PMF.pure_bind]
      change run P (fuel - (x.1 + 3)) (loopReturn control s x.2) = _
      rw [ih (loopReturn control s x.2) (fuel - (x.1 + 3)) (hpreserve s hs hp x hx) (by omega) rfl
        (by simpa only [loopReturn_pc] using hc) (by omega)]
      congr 1
      funext y
      simp only [Function.comp_def]
      congr 1 <;> omega
    · rw [show fuel = 3 + (fuel - 3) by omega, run_add,
        run_while_false P control condition body s hr hc hp]
      simp [whileLaw, hp]

/-- A runtime ranked loop with random body, ready for ordinary subsequent
calls. Its closed bound is linear in the iteration budget. -/
def whileOn {control condition : ℕ} {body : Stmt} {invariant : Memory → Prop}
    (cb : Returning control body (fun m => invariant m ∧ 0 < m condition))
    (rank : Memory → ℕ) (K : ℕ)
    (hpositive : ∀ m, invariant m → (0 < m condition ↔ 0 < rank m))
    (hpreserve : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        invariant (loopReturn control s z.2).mem)
    (hdecrease : ∀ s, invariant s.mem → 0 < s.mem condition →
      ∀ z ∈ (cb.law (loopTest condition s)).support,
        rank (loopReturn control s z.2).mem < rank s.mem)
    (hK : ∀ s, invariant s.mem → 0 < s.mem condition →
      cb.bound (loopTest condition s) ≤ K) (count : ℕ) :
    Returning control (.whilePos condition body)
      (fun m => invariant m ∧ rank m ≤ count) where
  law := whileLaw cb count
  bound _ := count * (K + 3) + 3
  within s hs z hz := (whileLaw_valid cb rank K hpreserve hdecrease hK count s hs.1 hs.2 z hz).1
  return_pc s hs z hz := by
    simpa [Stmt.size, Nat.add_assoc] using
      (whileLaw_valid cb rank K hpreserve hdecrease hK count s hs.1 hs.2 z hz).2.1
  running s hs _ z hz :=
    (whileLaw_valid cb rank K hpreserve hdecrease hK count s hs.1 hs.2 z hz).2.2
  correct P s fuel hs hr hc hf :=
    whileLaw_correct cb rank K hpositive hpreserve hdecrease hK count P s fuel hs.1 hs.2 hr hc hf

/-- The program's one real final halt, keeping its full live-memory peak. -/
def finish (s : State) : State := s.advance 1 s.pc s.mem true

@[simp] theorem finish_time (s : State) : (finish s).time = s.time + 1 := rfl

/-- Full machine law of a completed source call. Uniform extra fuel after the
stopping time does not change probabilities or resource counters. -/
theorem run_compile {control : ℕ} {code : Stmt} {pre : Memory → Prop}
    (c : Returning control code pre) (s : State) (fuel : ℕ)
    (hs : pre s.mem) (hpc : s.pc = 0) (hr : s.halted = false)
    (hf : c.bound s + 1 ≤ fuel) :
    run (compileWith control code) fuel s = (c.law s).map (fun z => finish z.2) := by
  have hc : At (compileWith control code) s.pc (fragment control code s.pc) := by
    rw [hpc, compileWith_eq_fragment]
    exact (At.self _).left
  rw [c.correct _ s fuel hs hr hc (by omega)]
  change (c.law s).bind _ = (c.law s).bind _
  apply bind_congr_support
  intro z hz
  have hb := c.within s hs z hz
  have hh : (compileWith control code)[z.2.pc]? = some .halt := by
    rw [c.return_pc s hs z hz, hpc, Nat.zero_add]
    exact compileWith_halt control code
  rw [show fuel - z.1 = 1 + (fuel - z.1 - 1) by omega, run_add, run_one,
    step_halt _ _ (c.running s hs hr z hz) hh, PMF.pure_bind]
  exact run_halted _ _ _ rfl

/-- Observation law packaging: a caller compares mathematical PMFs, with no
instruction layout or small-step proof in the consumer. -/
theorem outputLaw {control : ℕ} {code : Stmt} {pre : Memory → Prop}
    (c : Returning control code pre) {α : Type*} (observe : Memory → α)
    (s : State) (fuel : ℕ) (hs : pre s.mem) (hpc : s.pc = 0)
    (hr : s.halted = false) (hf : c.bound s + 1 ≤ fuel) :
    (run (compileWith control code) fuel s).map (fun t => observe t.mem) =
      (c.law s).map (fun z => observe z.2.mem) := by
  rw [c.run_compile s fuel hs hpc hr hf, PMF.map_comp]
  rfl

end Returning

end LinftySVP.Algorithm.Structured
