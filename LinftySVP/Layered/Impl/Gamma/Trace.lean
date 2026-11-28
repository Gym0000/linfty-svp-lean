import LinftySVP.Layered.Impl.Gamma.Charge

/-! Selecting a deterministic placed path once, before choosing the
relocation, limit or caller frame. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.Trace
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds
open scoped Classical

structure Result (w : Window) (t : Text) (s : State) (fuel : ℕ)
    (post : Memory → Prop) (bill : ℕ → ℕ) (z : ℕ × State) : Prop where
  count : z.1 ≤ fuel
  pc : z.2.pc = s.pc+(lowered t).size
  running : s.halted = false → z.2.halted = false
  returned : post z.2.mem
  placed : ∀ prog, s.halted = false → At prog s.pc (fragment ctl (lowered t) s.pc) →
    ∀ L, s.pc+(lowered t).size ≤ L →
      run prog z.1 s = PMF.pure z.2 ∧
      PrefixBounds prog s z.1 w.hi (w.env L).width ∧ z.2.time ≤ s.time+bill L

def Paths (w : Window) (t : Text) (pre : Memory → Prop) (fuel : ℕ)
    (post : Memory → Memory → Prop) (bill : Memory → ℕ → ℕ) :=
  ∀ s : State, pre s.mem → ∃ z, Result w t s fuel (post s.mem) (bill s.mem) z

namespace Paths
variable {w : Window} {t : Text} {pre : Memory → Prop} {fuel : ℕ}
  {post : Memory → Memory → Prop} {bill : Memory → ℕ → ℕ}
  (paths : Paths w t pre fuel post bill)

def choose (s : State) : ℕ × State :=
  if h : pre s.mem then (paths s h).choose else (0,s)

theorem chosen (s : State) (h : pre s.mem) :
    Result w t s fuel (post s.mem) (bill s.mem) (paths.choose s) := by
  rw [choose,dite_eq_left h]
  exact (paths s h).choose_spec

def execution : Returning ctl (lowered t) pre where
  law s := PMF.pure (paths.choose s)
  bound s := (paths.choose s).1
  within s _ z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact le_rfl
  return_pc s hs z hz := by obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact (paths.chosen s hs).pc
  running s hs live z hz := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact (paths.chosen s hs).running live
  correct prog s k hs live placed enough := by
    have span := (paths.chosen s hs).placed prog live placed _ le_rfl
    change (paths.choose s).1 ≤ k at enough
    rw [show k = (paths.choose s).1+(k-(paths.choose s).1) by omega,
      run_add,span.1,PMF.pure_bind,PMF.pure_bind]
    simp only [Nat.add_sub_cancel_left]

theorem observed {s : State} (hs : pre s.mem) {z : ℕ × State}
    (hz : z ∈ (paths.execution.law s).support) :
    Result w t s fuel (post s.mem) (bill s.mem) z := by
  exact ((PMF.mem_support_pure_iff _ _).mp hz) ▸ paths.chosen s hs

theorem bound (s : State) (hs : pre s.mem) : paths.execution.bound s ≤ fuel :=
  (paths.chosen s hs).count

end Paths

theorem ofSteps {w : Window} {t : Text} {m u : Memory} {k fuel : ℕ}
    {s : State} (entry : s.mem = m) (steps : Kit.Steps w t m u k)
    (count : k ≤ fuel) {post : Memory → Prop} (returned : post u) :
    ∃ z, Result w t s fuel post (fun L => w.unit L*k) z := by
  obtain ⟨v,mem,pc,live,path⟩ := steps s entry
  refine ⟨(k,v),count,pc,live,mem ▸ returned,?_⟩
  intro prog running atPc L placed
  have span := path prog running atPc L placed
  exact ⟨span.run,span.prefix,span.time⟩

theorem Result.weaken {w t s fuel post bill z} (path : Result w t s fuel post bill z)
    {bill' : ℕ → ℕ} (h : ∀ L, bill L ≤ bill' L) :
    Result w t s fuel post bill' z := by
  refine ⟨path.count,path.pc,path.running,path.returned,?_⟩
  intro prog running atPc L placed
  obtain ⟨run,bounds,time⟩ := path.placed prog running atPc L placed
  exact ⟨run,bounds,time.trans (Nat.add_le_add_left (h L) _)⟩

end LinftySVP.Layered.Main.Impl.Gamma.Trace
