import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Impl.Basic.Fuel

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Compose
open Main.Impl.Basic (USim)
open scoped Classical

/-- A placed simulation of the same text at every limit. The certificate
uses the stopping fuel for the least permitted limit. -/
def PortSimulation (s : Image) (a : Input) (t : Text) (q : Protocol) : Prop :=
  ∀ L, s.limit ≤ L → ∀ x : q.In, ∀ F : HProp,
    USim (s.prices.window a) L (lowered t) (fun m => holds (q.pre x ∗ F) m)
      (q.model x) (fun y m => holds (q.post y ∗ F) m)

private theorem halts (s : Image) (a : Input) (t : Text) (q : Protocol)
    (input : q.In = Unit) (sim : PortSimulation s a t q) :
    ∃ K, Halts ctl (lowered t) q.entry K := by
  haveI : Subsingleton q.In := input.symm ▸ inferInstanceAs (Subsingleton Unit)
  let x : q.In := input.symm ▸ ()
  obtain ⟨K,h⟩ := sim s.limit le_rfl x emp
  refine ⟨K,fun st ⟨y,hy⟩ live => ?_⟩
  have e : x = y := Subsingleton.elim _ _
  exact (h st (by simpa [e] using hy) live).2

/-- Package a placed simulation into the frozen certificate and contract.
The arbitrary frame appears in each use of the simulation. -/
def rowOfSimulation (s : Image) (i : Id)
    (unit : ∀ a w (req : Request a i),
      (port s.prices s.base.image.reduction a w req).In = Unit)
    (decode : ∀ a w (req : Request a i),
      let q := port s.prices s.base.image.reduction a w req
      ∀ y m, holds (q.post y) m → q.decode m = y)
    (sim : ∀ a w (req : Request a i),
      available s.prices s.base.image.reduction a w req →
      PortSimulation s a (s.text i) (port s.prices s.base.image.reduction a w req)) :
    s.Row i where
  certificate a w req ok :=
    let h := halts s a _ _ (unit a w req) (sim a w req ok)
    ⟨canon h.choose_spec,h.choose,fun st _ => by rw [canon_bound]⟩
  refines a w req ok L hl := by
    apply Sim.toRefines (halts s a _ _ (unit a w req) (sim a w req ok)).choose_spec
    · intro x m h
      exact ⟨x,h⟩
    · exact decode a w req
    · intro x st F h live
      obtain ⟨_,runs⟩ := sim a w req ok L hl x F
      exact (runs st h live).1

theorem result_decode {p : Prices} {a : Input} {w : Window} {upper : ℕ}
    {y : Finset (Vec a.n)} {m : Memory}
    (h : holds (resultRep p a w upper y) m) : readCollection p a m = y := by
  obtain ⟨d,j,_,active,stored⟩ := holds_right h
  exact (readCollection_of_journal p a j m ⟨d,stored⟩).trans active

theorem support_budgeted {α : Type} {law : PMF α} {y : α} {k : ℕ}
    (hy : y ∈ law.support) : (y,k) ∈ (budgeted k law).dist.support :=
  (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩

theorem USim.budget {w : Window} {L : ℕ} {t : Stmt} {P : Memory → Prop}
    {α : Type} {Q : α → Memory → Prop} {c : Comp α} {law : PMF α} {k : ℕ}
    (run : USim w L t P c Q) (value : c.value = law) (cost : c.OpsLe k) :
    USim w L t P (budgeted k law) Q := by
  apply Main.Impl.Basic.USim.weaken run (fun _ h => h) (by simpa using value) ?_ (fun _ _ _ h => h)
  intro y j h
  refine ⟨k,support_budgeted ?_,cost _ h⟩
  rw [← value]
  exact (PMF.mem_support_map_iff ..).mpr ⟨(y,j),h,rfl⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
