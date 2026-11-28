import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBankOp
import LinftySVP.Layered.Impl.ReduceBasis.MVExecutedCount
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowSupport

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank ReturningHorizonBounds LinkedBounds

/-- The path at PC zero contains only source memories and source fetches. -/
private inductive Trace (P : Program) (w : Window) (E : Finset ℕ) : ℕ → Memory → ℕ → Memory → ℕ → Prop
  | done (pc u) : Trace P w E pc u pc u 0
  | next {pc u last out k} (i : Instr) (fetch : P[pc]?=some i)
      (own : extraAccess E (w.env 0).width u i)
      (bounds : WordRAM.Compiler.InstructionBounds w.hi (w.env 0).width u i)
      (tail : Trace P w E (i.exec pc u).1 (i.exec pc u).2 last out k) :
      Trace P w E pc u last out (1+k)

theorem fetchOfLiveTail {P : Program} {s mid z : State} {k : ℕ}
    (first : mid∈(Algorithm.step P s).support) (tail : z∈(run P k mid).support)
    (live : s.halted=false) (out : z.halted=false) : ∃ i, P[s.pc]?=some i := by
  cases fetch : P[s.pc]? with
  | some i => exact ⟨i,rfl⟩
  | none =>
    simp [Algorithm.step,FasterSVP.RAM.step,live,fetch] at first
    subst mid
    rw [Algorithm.run_halted P k {s with halted := true} rfl] at tail
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp tail
    contradiction

private theorem collect {P w E k s z} (ret : z∈(Algorithm.run P k s).support) (live : s.halted=false)
    (out : z.halted=false) (seen : AtSteps P k s (extraAccess E (w.env 0).width))
    (bounds : PrefixBounds P s k w.hi (w.env 0).width) : Trace P w E s.pc s.mem z.pc z.mem k := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ret
    exact .done _ _
  | succ k ih =>
    obtain ⟨m,step,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ret
    change m∈(Algorithm.step P s).support at step
    have initial : s∈(Algorithm.run P 0 s).support := (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨i,fetch⟩ := fetchOfLiveTail step tail live out
    have guard := seen 0 (by omega) s initial live i fetch
    have det : ∀ r, i≠.randBit r := by rintro r rfl; exact guard
    have on : i≠.halt := by rintro rfl; exact guard
    rw [step_deterministic P s i live fetch on det] at step
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
    have reach (j : ℕ) (a : State) (ha : a∈(Algorithm.run P j (deterministicState s i)).support) :
        a∈(Algorithm.run P (j+1) s).support := by
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      exact ⟨_,by change deterministicState s i ∈ (Algorithm.step P s).support; rw [step_deterministic P s i live fetch on det]; simp,ha⟩
    rw [Nat.add_comm k 1]
    apply Trace.next i fetch guard (bounds 0 (by omega) s initial live i fetch)
    exact ih tail rfl (fun j h a ha => seen (j+1) (by omega) a (reach j a ha))
      (fun j h a ha => bounds (j+1) (by omega) a (reach j a ha))

/-- Local instruction facts still needed after an ordinary source-window proof.
The reference execution starts at zero, with the caller's actual source memory. -/
def Accesses (w : Window) (E : Finset ℕ) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u, P u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u)
    (⟨0,u,false,0,0⟩ : State) (extraAccess E (w.env 0).width)

private theorem chargeOne {T X L base len u} (o : Instr) (cap : base+len≤L)
    (jump : JumpRange base (base+len) o)
    (safe : (∀ a∈memoryAddresses u o, a<T) ∧ ∀ z∈operands u o, bits z≤X) :
    WordRAM.Compiler.InstructionBounds T X u o ∧ FitsPrice (addressBits (max T L)) X u o := by
  have small (a : ℕ) (h : a<T) : a<2^addressBits (max T L) := h.trans_le (address_bound T L)
  have dst (a : ℕ) (h : a≤L) : a<2^addressBits (max T L) :=
    lt_of_le_of_lt (h.trans (le_max_right ..)) (Nat.lt_size_self _)
  cases o <;> simp_all [WordRAM.Compiler.InstructionBounds,FitsPrice,pricedAddresses,memoryAddresses,operands,JumpRange]
  exact dst _ (jump.2.trans cap)

private theorem place {w E t pc u endPc out k} (path : Trace (fragment ctl (lowered t) 0) w E pc u endPc out k)
    (hi : 256<w.hi) (base : ℕ) (s : State) (atPc : s.pc=base+pc) (entry : Aligned u s.mem) :
    ∃ z : State, z.pc=base+endPc ∧ Aligned out z.mem ∧ SameOutside E s.mem z.mem ∧
      (s.halted=false → z.halted=false) ∧ ∀ prog, s.halted=false →
      At prog base (fragment ctl (lowered (code t)) base) → ∀ L, base+(lowered t).size≤L → Span w L prog s z k := by
  induction path generalizing s with
  | done pc u =>
    exact ⟨s,atPc,entry,SameOutside.refl _ _,id,fun _ _ _ _ _ => ⟨rfl,by intro j hj; omega,by simp⟩⟩
  | @next pc u endPc out k i fetch own bounds rest ih =>
    let o := relocate base (renameInstruction i)
    let mid := deterministicState s o
    obtain ⟨nextPc,aligned,frame⟩ := renamedEffect i base pc entry own
    have eqm : Aligned (i.exec pc u).2 mid.mem := by change Aligned _ (o.exec s.pc s.mem).2; rwa [atPc]
    have fr : SameOutside E s.mem mid.mem := by change SameOutside _ _ (o.exec s.pc s.mem).2; rwa [atPc]
    obtain ⟨z,pc',endAl,endFr,live,tail⟩ := ih mid (by (change (o.exec s.pc s.mem).1=_; rw [atPc]; exact nextPc)) eqm
    refine ⟨z,pc',endAl,fr.trans endFr,fun _ => live rfl,?_⟩
    intro prog on linked L room
    have atBase : fragment ctl (lowered (code t)) base =
        ((fragment ctl (lowered t) 0).map renameInstruction).map (relocate base) := by
      rw [←(renameFragment t 0),←fragment_relocate,Nat.add_zero]
    have look : (fragment ctl (lowered (code t)) base)[pc]?=some o := by simp [atBase,fetch,o]
    have gets : prog[s.pc]?=some o := by
      rw [atPc,linked pc (List.getElem?_eq_some_iff.mp look).choose,look]
    have jump := fragment_jumps ctl (lowered (code t)) base o (List.mem_of_getElem? look)
    rw [renameSize] at jump
    have sa := renamedSafe i base hi entry own bounds
    obtain ⟨bounded,price⟩ := chargeOne o room jump ⟨sa.1,fun v h => (sa.2 v h).trans (Kit.width_mono w L)⟩
    have det : o≠.halt ∧ ∀ a, o≠.randBit a := by
      cases i <;> simp_all [o,extraAccess,relocate,renameInstruction]
    have single : Span w L prog s mid 1 := ⟨by rw [run_one]; exact step_deterministic prog s o on gets det.1 det.2,
      Constructors.ResourceRulesReturning.one prog s o _ _ gets bounded,by
        change s.time + instructionCost s.mem o ≤ s.time + w.unit L * 1
        simpa [Window.unit] using Nat.add_le_add_left (cost_le_price price) s.time⟩
    exact single.join (tail prog rfl linked L room)

/-- Lift ordinary window safety using only tests on the executed raw instructions. -/
theorem phase_of_accesses {w E t P} (hi : 256<w.hi) (size : (lowered t).size≤w.hi)
    (source : InstallWindow.Safety w t P) (access : Accesses w E t P) : Phase w E t P := by
  intro u n pre al
  obtain ⟨v,k,raw⟩ := source u pre
  let a : State := ⟨0,u,false,0,0⟩
  let program := fragment ctl (lowered t) 0
  obtain ⟨endState,mem,stop,live,run⟩ := raw a rfl
  have path := run program rfl (At.self program) (lowered t).size (by simp [a])
  have bs := path.prefix
  have width : (w.env (lowered t).size).width=(w.env 0).width := by simp [Window.env,max_eq_left size]
  rw [width] at bs
  have check := access u pre
  rw [Executed.of_steps raw] at check
  have tr := collect (s := a) (z := endState) (by rw [path.run]; simp) rfl (live rfl) check bs
  change endState.pc=0+(lowered t).size at stop
  simp only [Nat.zero_add] at stop
  rw [stop,mem] at tr
  let ret := virtual v
  have eq : Aligned v ret := fun i => by change v (number (number i))=v i; rw [twice]
  have placed (s : State) (h : s.mem=n) := place tr hi s.pc s (Nat.add_zero _).symm (h ▸ al)
  obtain ⟨z,_,pair,fr,_⟩ := placed ⟨0,n,false,0,0⟩ rfl
  refine ⟨v,ret,k,raw,?_,(pair.unique eq) ▸ fr,eq⟩
  intro s h
  obtain ⟨y,pc,same,_,endLive,run⟩ := placed s h
  rw [renameSize]
  exact ⟨y,same.unique eq,pc,endLive,run⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
