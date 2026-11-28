import LinftySVP.Layered.Impl.Terminal.Program
import LinftySVP.Layered.Impl.Terminal.CallSim

/-! Assembly of the terminal row from the physical nonempty runs. The empty
wire case is discharged here. The two remaining arguments are concrete placed
execution judgments of the installed code: fuel independent of L, and framed
simulation for each L. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Component
open Algorithm Structured Model Kit Compose
open scoped Classical

def HasEntries {α : Type} (xs ys : List α) : Prop := xs ≠ [] ∨ ys ≠ []

/-- Required even for selectors without semantic specifications. -/
def NonemptyHalts (s : Image) : Prop :=
  ∀ (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B),
    HasEntries xs ys → s.available r (.terminal d z xs ys b) w →
      ∃ K, Halts ctl (lowered (code s)) (protocol r sm a w (.terminal d z xs ys b)).entry K

/-- This is pointwise at a live physical entry. The model and the represented
return are exactly those of the frozen terminal request. -/
def NonemptySim (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) : Prop :=
  ∀ (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B),
    HasEntries xs ys → s.available r (.terminal d z xs ys b) w → ∀ L, s.limit ≤ L →
      let p := protocol r sm a w (.terminal d z xs ys b)
      ∀ (x : p.In) (st : State) F, holds (p.pre x ∗ F) st.mem → st.halted = false →
        CallSim.SimAt w L (code s) st (p.model x) (fun y m => holds (p.post y ∗ F) m)

private def chosen {t : Text} {p : Protocol} (h : ∃ K, Halts ctl (lowered t) p.entry K) :
    Certificate t p :=
  ⟨canon h.choose_spec,h.choose,fun st _ => (canon_bound h.choose_spec st).le⟩

private theorem chosen_contract {t : Text} {p : Protocol} {w : Window} {L : ℕ}
    (h : ∃ K, Halts ctl (lowered t) p.entry K)
    (unique : ∀ y m, holds (p.post y) m → p.decode m = y)
    (run : ∀ x (st : State) F, holds (p.pre x ∗ F) st.mem → st.halted = false →
      CallSim.SimAt w L t st (p.model x) (fun y m => holds (p.post y ∗ F) m)) :
    Contract (chosen h) w L :=
  Sim.toRefines h.choose_spec (fun x _ hx => ⟨x,hx⟩) unique run

private theorem transport {t u : Text} {p : Protocol} {c : Certificate t p} {w L}
    (e : t=u) (h : Contract c w L) : Contract (e ▸ c : Certificate u p) w L := by
  cases e
  exact h

private theorem entries {α : Type} {xs ys : List α} (h : ¬ (xs=[] ∧ ys=[])) : HasEntries xs ys := by
  classical
  by_cases a : xs=[]
  · exact Or.inr (fun b => h ⟨a,b⟩)
  · exact Or.inl a

end LinftySVP.Layered.Main.Impl.Terminal.Component
