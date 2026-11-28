import LinftySVP.Algorithm.Constructors.ResourceRules
import LinftySVP.Algorithm.LinkedSourceBounds
import LinftySVP.Algorithm.Procedure
import LinftySVP.Implementation.MachineRepresentation

/-! Prefix resources for returning calls in the same physical caller.

The continuation is indexed by each supported *actual* return count. Every
observation horizon is covered, including horizons before any return. Ambient
envelopes make widening sound without asking a continuation to satisfy a
smaller envelope. No executable, stopping law, or loop constructor is added.
-/
noncomputable section

namespace LinftySVP.Algorithm.Constructors.ResourceRulesReturning
open Structured LinkedBounds Resources

/-- A continuation property of an existing stopping law, on the existing run. -/
def Continues (P : Program) (s : State) (law : PMF (ℕ × State))
    (cells width : ℕ) : Prop :=
  ∀ h, (∀ z ∈ law.support, z.1 ≤ h →
    PrefixBounds P z.2 (h - z.1) cells width) → PrefixBounds P s h cells width

theorem one (P : Program) (s : State) (i : Instr) (cells width : ℕ)
    (hi : P[s.pc]? = some i)
    (hb : WordRAM.Compiler.InstructionBounds cells width s.mem i) :
    PrefixBounds P s 1 cells width := by
  intro k hk u hu _ j hj
  have hk : k = 0 := by omega
  subst k
  have hu := (PMF.mem_support_pure_iff _ _).mp hu
  subst u
  have he : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  exact hb

/-- An exact boundary is useful even when the observer stops before it. -/
theorem Continues.exact {P : Program} {s : State} {n cells width : ℕ}
    {boundary : PMF State} (he : run P n s = boundary)
    (hb : PrefixBounds P s n cells width) :
    Continues P s (boundary.map (fun t => (n, t))) cells width := by
  intro h next
  by_cases hn : h < n
  · exact hb.restrict (by omega)
  · have ha := hb.append (second := h-n) he (fun t ht =>
      next (n,t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t,ht,rfl⟩) (by omega))
    simpa only [Nat.add_sub_of_le (by omega : n ≤ h)] using ha

theorem Continues.pure {P : Program} {s t : State} {n cells width : ℕ}
    (he : run P n s = PMF.pure t) (hb : PrefixBounds P s n cells width) :
    Continues P s (PMF.pure (n,t)) cells width := by
  simpa only [PMF.pure_map] using Continues.exact he hb

/-- The sum is of actual stopping counts, not of the declared fuel bounds. -/
theorem Continues.bind {P : Program} {s : State} {a : PMF (ℕ × State)}
    {b : State → PMF (ℕ × State)} {cells width : ℕ}
    (ha : Continues P s a cells width)
    (hb : ∀ x ∈ a.support, Continues P x.2 (b x.2) cells width) :
    Continues P s (a.bind fun x => (b x.2).map fun y => (x.1+y.1,y.2)) cells width := by
  intro h next
  apply ha h
  intro x hx hxh
  apply hb x hx (h-x.1)
  intro y hy hyh
  have hz : (x.1+y.1,y.2) ∈
      (a.bind fun x => (b x.2).map fun y => (x.1+y.1,y.2)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨x,hx,(PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩⟩
  simpa only [Nat.sub_sub] using next _ hz (by dsimp only; omega)

theorem Continues.bind_map {α : Type*} {P : Program} {s : State} {a : PMF α}
    {f : α → ℕ × State} {b : α → PMF (ℕ × State)} {cells width : ℕ}
    (ha : Continues P s (a.map f) cells width)
    (hb : ∀ x ∈ a.support, Continues P (f x).2 (b x) cells width) :
    Continues P s (a.bind fun x => (b x).map fun y => ((f x).1+y.1,y.2)) cells width := by
  intro h next
  apply ha h
  intro z hz hzh
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  apply hb x hx (h-(f x).1)
  intro y hy hyh
  have hz : ((f x).1+y.1,y.2) ∈
      (a.bind fun x => (b x).map fun y => ((f x).1+y.1,y.2)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨x,hx,(PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩⟩
  simpa only [Nat.sub_sub] using next ((f x).1+y.1,y.2) hz (by dsimp only; omega)

theorem Continues.prepend {P : Program} {s t : State} {n cells width : ℕ}
    {law : PMF (ℕ × State)} (he : run P n s = PMF.pure t)
    (hb : PrefixBounds P s n cells width) (ht : Continues P t law cells width) :
    Continues P s (law.map fun z => (n+z.1,z.2)) cells width := by
  simpa only [PMF.pure_bind] using (Continues.pure he hb).bind (b := fun _ => law) (by
    intro x hx
    have hx := (PMF.mem_support_pure_iff _ _).mp hx
    subst x
    exact ht)

theorem transfer_prefix (P : Program) (s : State) (control target cells width : ℕ)
    (hr : s.halted = false) (hp : At P s.pc [.const control 1, .jmpPos control target])
    (hc : control < cells) (hw : 1 ≤ width) : PrefixBounds P s 2 cells width := by
  have hconst : P[s.pc]? = some (.const control 1) := by simpa using hp 0 (by simp)
  have hfirst := one P s (.const control 1) cells width hconst ⟨hc,hw⟩
  have he : run P 1 s = PMF.pure (constState s control 1) := by
    rw [run_one]
    exact step_const P s control 1 hr hconst
  change PrefixBounds P s (1+1) cells width
  apply hfirst.append he
  intro t ht
  have ht := (PMF.mem_support_pure_iff _ _).mp ht
  subst t
  apply one P (constState s control 1) (.jmpPos control target) cells width _ hc
  simpa [constState, FasterSVP.RAM.State.advance] using hp 1 (by simp)

end LinftySVP.Algorithm.Constructors.ResourceRulesReturning
