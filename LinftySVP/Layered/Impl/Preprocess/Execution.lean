import LinftySVP.Layered.Impl.Build.Sim

/-! Termination for a fixed call site with a uniform local fuel sum. The
refinement at a placed limit uses the canonical stopping law. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit Compose Constructors Resources ResourceRulesReturning LinkedBounds
open scoped Classical

/-- The chosen child's installed entry supplies actual termination.
The refinement keeps the caller's quantified child contract. -/
structure SelectedChild (s : Image) : Prop where
  spec : ReductionSpec s.reduction
  call : s.CallAt s.reduction s.smallSolver .reduction

def Bounded (t : Text) (s : State) (K : ℕ) (out : Memory → Prop) : Prop :=
  ∃ law, StopsWithin ctl (lowered t) s law K ∧ ∀ z ∈ law.support, out z.2.mem

namespace Bounded

theorem steps {w : Window} {t : Text} {s : State} {m : Memory} {k K : ℕ} {Q : Memory → Prop}
    (run : Steps w t s.mem m k) (live : s.halted = false) (cost : k ≤ K) (out : Q m) :
    Bounded t s K Q := by
  obtain ⟨u,mem,pc,alive,placed⟩ := run s rfl
  refine ⟨PMF.pure (k,u),⟨live,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ cost
  · intro z hz
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ pc
  · intro z hz
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ alive live
  · intro p fuel hp enough
    have burn : fuel = k+(fuel-k) := (Nat.add_sub_of_le (cost.trans enough)).symm
    rw [PMF.pure_bind]
    conv_lhs => rw [burn,run_add,(placed p live hp _ le_rfl).run,PMF.pure_bind]
  · intro z hz
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ (mem.symm ▸ out)

theorem seq {a b : Text} {s : State} {A B : ℕ} {P Q : Memory → Prop}
    (first : Bounded a s A P)
    (next : ∀ t : State, t.halted = false → P t.mem → Bounded b t B Q) :
    Bounded (.seq a b) s (A+B) Q := by
  obtain ⟨la,ha,pa⟩ := first
  let T (z : ℕ × State) (hz : z ∈ la.support) := next z.2 (ha.running z hz) (pa z hz)
  let lb := fun z : ℕ × State => if hz : z ∈ la.support then (T z hz).choose else PMF.pure z
  have hb (z : ℕ × State) (hz : z ∈ la.support) :
      StopsWithin ctl (lowered b) z.2 (lb z) B ∧ ∀ y ∈ (lb z).support, Q y.2.mem := by
    simpa only [lb,dite_eq_left hz] using (T z hz).choose_spec
  let law := la.bind fun z => (lb z).map fun y => (z.1+y.1,y.2)
  refine ⟨law,⟨ha.live,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Nat.add_le_add (ha.within x hx) ((hb x hx).1.within y hy)
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    change y.2.pc=s.pc+((lowered a).size+(lowered b).size)
    rw [(hb x hx).1.return_pc y hy,ha.return_pc x hx,Nat.add_assoc]
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hb x hx).1.running y hy
  · intro prog fuel place enough
    change At prog s.pc (fragment ctl (.seq (lowered a) (lowered b)) s.pc) at place
    rw [ha.correct prog fuel place.first (by omega),show law = _ from rfl,PMF.bind_bind]
    apply bind_congr_support
    intro x hx
    have cnt := ha.within x hx
    rw [(hb x hx).1.correct prog (fuel-x.1)
      (by simpa only [ha.return_pc x hx] using place.second) (by omega),PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    congr 1
    omega
  · intro z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hb x hx).2 y hy

theorem whenLive {t : Text} {s : State} {K : ℕ} {Q : Memory → Prop}
    (live : s.halted = false) (pos : 0 < s.mem 3)
    (yes : ∀ u : State, u.mem = s.mem → u.halted = false → Bounded t u K Q) :
    Bounded (Image.whenLive t) s (1+K) Q := by
  let u := testState 3 (s.pc+3) s
  obtain ⟨law,h,hq⟩ := yes u rfl rfl
  have pc : u.pc=s.pc+3 := by simp [u,testState_pc,pos]
  refine ⟨law.map (fun z => (1+z.1,z.2)),⟨live,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Nat.add_le_add_left (h.within y hy) 1
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    change y.2.pc=s.pc+((lowered t).size+0+3)
    rw [h.return_pc y hy,pc]
    omega
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h.running y hy
  · intro prog fuel place enough
    change At prog s.pc (fragment ctl (.ifPos 3 (lowered t) .skip) s.pc) at place
    obtain ⟨head,_,_,branch⟩ := Returning.if_parts place
    have run1 : run prog 1 s = PMF.pure u := by
      apply test_run live
      simpa [Stmt.size] using head
    conv_lhs => rw [show fuel=1+(fuel-1) by omega,run_add,run1,PMF.pure_bind]
    rw [h.correct prog (fuel-1) (by simpa only [pc,Stmt.size,Nat.add_zero] using branch) (by omega),
      PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    congr 1
    omega
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hq y hy

end Bounded

theorem simSteps {w : Window} {t : Text} {s : State} {u : Memory} {k fee L : ℕ}
    {β : Type} {out : β → Memory → Prop} {value : β}
    (path : Steps w t s.mem u k) (live : s.halted = false) (hk : k ≤ fee)
    (rep : out value u) :
    Sim ctl (w.unit L) L (w.env L) (lowered t) s (Model.costed fee value) out :=
  (Sim.ofSteps path s rfl live hk value).weaken rfl (fun _ k h => ⟨k,h,le_rfl⟩)
    (by rintro _ _ _ ⟨rfl,rfl⟩; exact rep)

end LinftySVP.Layered.Main.Impl.Preprocess
