import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelAccess

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds LinkedBounds
open Constructors Resources ResourceRulesReturning
open private Kit.Steps.testSpan Kit.Steps.transferSpan from LinftySVP.Layered.Impl.Kit

/-- Record the width supplied by the atomic and control rules before weakening it
to the code placement. The bound is consequently independent of its linked PC. -/
structure OperandSpan (w : Window) (L : ℕ) (prog : Program) (s z : State) (k : ℕ) : Prop where
  run : Algorithm.run prog k s=PMF.pure z
  «prefix» : PrefixBounds prog s k w.hi (w.env L).width
  time : z.time ≤ s.time+w.unit L*k
  reads : AtSteps prog k s (fun u i => ∀ x∈operands u i, bits x≤(w.env 0).width)

def OperandSteps (w : Window) (t : Text) (u v : Memory) (k : ℕ) : Prop :=
  ∀ s : State, s.mem=u → ∃ z : State, z.mem=v ∧ z.pc=s.pc+(lowered t).size ∧
    (s.halted=false → z.halted=false) ∧ ∀ prog, s.halted=false →
      At prog s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size≤L → OperandSpan w L prog s z k

theorem OperandSteps.steps {w t u v k} (path : OperandSteps w t u v k) : Steps w t u v k := by
  intro s hm
  obtain ⟨z,m,pc,on,go⟩ := path s hm
  refine ⟨z,m,pc,on,fun p live atP L bound => ?_⟩
  have rr := go p live atP L bound
  exact ⟨rr.run,rr.prefix,rr.time⟩

private theorem appendChecks {P s z a b Q} (first : AtSteps P a s Q) (cut : run P a s=PMF.pure z)
    (last : AtSteps P b z Q) : AtSteps P (a+b) s Q := by
  intro j hj u hu
  by_cases before : j<a
  · exact first j before u hu
  · rw [show j=a+(j-a) by omega,run_add,cut,PMF.pure_bind] at hu
    exact last (j-a) (by omega) u hu

private theorem oneCheck {P : Program} {s : State} {i : Instr} {Q : Memory → Instr → Prop}
    (hit : P[s.pc]?=some i) (ok : Q s.mem i) : AtSteps P 1 s Q := by
  intro j hj u hu _ o fetch
  obtain rfl : j=0 := by omega
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl := Option.some.inj (fetch.symm.trans hit)
  exact ok

theorem transferAccess {p : Program} {s : State} {target} {Q : Memory → Instr → Prop} (live : s.halted=false)
    (placed : At p s.pc [.const ctl 1,.jmpPos ctl target]) (first : Q s.mem (.const ctl 1))
    (jump : Q (s.mem.update ctl 1) (.jmpPos ctl target)) : AtSteps p 2 s Q := by
  have c : p[s.pc]?=some (.const ctl 1) := by simpa using placed 0 (by simp)
  apply appendChecks (b := 1) (oneCheck c first) (z := deterministicState s (.const ctl 1))
  · rw [run_one]; exact step_deterministic p s _ live c (by decide) (by intro r h; cases h)
  · exact oneCheck (placed 1 (by simp)) jump

theorem OperandSpan.join {w L prog s u v k j} (f : OperandSpan w L prog s u k) (g : OperandSpan w L prog u v j) :
    OperandSpan w L prog s v (k+j) := by
  have a : Span w L prog s u k := ⟨f.run,f.prefix,f.time⟩
  have c := a.join (⟨g.run,g.prefix,g.time⟩)
  exact ⟨c.run,c.prefix,c.time,appendChecks f.reads f.run g.reads⟩

theorem OperandSteps.skip (w : Window) (u : Memory) : OperandSteps w .skip u u 0 := by
  intro s hs
  obtain ⟨z,mem,pc,on,go⟩ := Steps.skip w u s hs
  exact ⟨z,mem,pc,on,fun p live atP L bound => by
    have ord := go p live atP L bound
    exact ⟨ord.run,ord.prefix,ord.time,fun j hj => by omega⟩⟩

theorem OperandSteps.atom {w m} (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) : OperandSteps w (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  intro s hs
  obtain ⟨z,mem,pc,on,go⟩ := Steps.atom op det safe s hs
  refine ⟨z,mem,pc,on,fun p live atP L bound => ?_⟩
  have ord := go p live atP L bound
  refine ⟨ord.run,ord.prefix,ord.time,oneCheck (i := (op.lower bank 0).instruction) ?_ (hs ▸ safe.2)⟩
  simpa [fragment,locations,Event.instruction,Named.Stmt.lower] using
    atP 0 (by simp [fragment,locations,Named.Stmt.lower])

theorem OperandSpan.test {w : Window} {L : ℕ} {p : Program} {s : State} {r target : ℕ}
    (live : s.halted=false) (placed : p[s.pc]?=some (.jmpPos r target))
    (dst : target≤L) (reg : r<w.hi) (word : bits (s.mem r)≤(w.env 0).width) :
    OperandSpan w L p s (testState r target s) 1 := by
  have ord := Kit.Steps.testSpan live placed dst reg word
  exact ⟨ord.run,ord.prefix,ord.time,oneCheck placed (by simpa [operands] using word)⟩

theorem OperandSpan.transfer {w : Window} {L : ℕ} {p : Program} {s : State} {target : ℕ}
    (live : s.halted=false) (placed : At p s.pc [.const ctl 1,.jmpPos ctl target])
    (dst : target≤L) (reg : ctl<w.hi) : OperandSpan w L p s (transfer ctl target s) 2 := by
  have ord := Kit.Steps.transferSpan live placed dst reg
  have one : bits (1:ℤ)≤(w.env 0).width := by change 1 ≤ _; simp [Window.env]
  refine ⟨ord.run,ord.prefix,ord.time,transferAccess live placed ?_ ?_⟩ <;> simpa [operands] using one

theorem OperandSteps.atSource {w t u v k} (run : OperandSteps w t u v k) :
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State)
      (fun a i => ∀ z∈operands a i, bits z≤(w.env 0).width) := by
  rw [Executed.of_steps run.steps]
  obtain ⟨_,_,_,_,go⟩ := run (⟨0,u,false,0,0⟩ : State) rfl
  exact (go _ rfl (At.self _) (lowered t).size (by simp)).reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
