import LinftySVP.Layered.Heap
import LinftySVP.Layered.Price
import LinftySVP.Algorithm.Constructors.ResourceRulesReturning

/-! Placed fragments use the caller's existing continuation and resource envelope. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds

abbrev FragmentPrefix {ctl : ℕ} {a : Stmt} {p : Memory → Prop}
    (c : Returning ctl a p) (P : HProp) (limit : ℕ) (env : Envelope) : Prop :=
  ∀ prog s F, holds (P ∗ F) s.mem → s.halted = false →
    At prog s.pc (fragment ctl a s.pc) → s.pc + a.size ≤ limit →
    ∀ cells width, env.cells ≤ cells → env.width ≤ width →
      Continues prog s (c.law s) cells width

theorem atom_prefix {ctl L : ℕ} {op : Op} {P : HProp} {e : Envelope}
    (safe : ∀ m, holds P m → WordRAM.Compiler.InstructionBounds e.cells e.width m op.instruction) :
    FragmentPrefix (Returning.atom ctl op) P L e := by
  intro prog s F hs hr hp _ cells width hc hw
  apply Continues.exact (run_atom prog ctl op s hr hp)
  apply one prog s op.instruction cells width
  · simpa [fragment, locations, Event.instruction] using hp 0 (by simp [fragment, locations])
  · exact Resources.instruction_mono _ _ hc hw (safe _ (holds_left hs))

theorem test_run {prog : Program} {s : State} {r target : ℕ} (live : s.halted = false)
    (hp : prog[s.pc]? = some (.jmpPos r target)) :
    run prog 1 s = PMF.pure (testState r target s) := by
  rw [run_one]
  exact step_deterministic prog s _ live hp (by intro h; cases h) (by intro a h; cases h)

theorem loop_exit_prefix {ctl r cells width : ℕ} {body : Stmt} {prog : Program} {s : State}
    (placed : At prog s.pc (fragment ctl (.whilePos r body) s.pc)) (live : s.halted = false)
    (off : ¬0 < s.mem r) (hc : max ctl r < cells) (hw : 1 ≤ width) :
    Continues prog s (PMF.pure (3,loopExit ctl r body s)) cells width := by
  apply Continues.pure (run_while_false prog ctl r body s live placed off)
  obtain ⟨head,exitAt,_,_⟩ := placed.whileParts
  apply (one prog s _ cells width head (show r < cells by omega)).append (second := 2) (test_run live head)
  intro t ht
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
  apply transfer_prefix prog _ ctl (s.pc+body.size+5) cells width rfl _ (by omega) hw
  simpa only [testState_pc,ite_eq_right off] using exitAt

theorem standalone_prefix {ctl L : ℕ} {a : Stmt} {p : Memory → Prop} {e : Envelope}
    {c : Returning ctl a p} {P F : HProp} (hp : FragmentPrefix c P L e)
    (s : State) (hs : holds (P ∗ F) s.mem) (entry : p s.mem)
    (pc : s.pc = 0) (live : s.halted = false) (place : a.size ≤ L) (fuel : ℕ) :
    PrefixBounds (compileWith ctl a) s fuel e.cells e.width := by
  have placed : At (compileWith ctl a) s.pc (fragment ctl a s.pc) := by
    rw [pc, compileWith_eq_fragment]
    exact (At.self _).left
  apply hp _ s F hs live placed (by simpa [pc] using place) _ _ le_rfl le_rfl fuel
  intro z hz _
  apply PrefixBounds.at_halt
  rw [c.return_pc s entry z hz, pc, Nat.zero_add]
  exact compileWith_halt _ _

theorem sourceBounds_of_dense {prog : Program} {s : State} {fuel cells width : ℕ}
    (h : PrefixBounds prog s fuel cells width) (dense : Dense s.mem cells) :
    WordRAM.Compiler.SourceBounds prog (WordRAM.Source.normalize prog s) fuel cells width :=
  h.sourceBounds (dense_iff_tail.mp dense)

end LinftySVP.Layered
