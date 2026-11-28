import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedZeroKernel
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds

/-! Uniform mapped results for the zero-rank execution, and assembly from
positive-rank budgets. The exact consumer borrows the actual selected
pointer from the very same run used for the budget. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

def resources (positiveSteps : ∀ {m d}, ℕ → Mat m d → ℕ) (positiveWords : ∀ {m d}, Mat m d → ℕ) :
    UniformPreparedResources :=
  .ofBounds (fun {m d} t C => if d=0 then zeroSteps m else positiveSteps t C)
    (fun {m d} C => if d=0 then zeroWords m else positiveWords C)

/-- The remaining bounded fragment type uses only positive-rank seeds. -/
def PositivePrepared (steps : ∀ {m d}, ℕ → Mat m d → ℕ) (words : ∀ {m d}, Mat m d → ℕ) : Prop :=
  ∀ {m r} (t : ℕ) (C : Mat m (r+1)), 257<t → ∃ D : Finset ℕ,
    FragmentIn Pick.prepared D (Represents (facts (Rank.seed t C))) (fun _ => True)
      ⟨steps t C,Rank.limit t m (r+1),words C+addressBits (Rank.limit t m (r+1))+2⟩

theorem endpointOfPositive {steps : ∀ {m d}, ℕ → Mat m d → ℕ} {words : ∀ {m d}, Mat m d → ℕ}
    (pos : PositivePrepared (fun t C => steps t C) (fun C => words C)) :
    UniformPreparedSpec.Endpoint (resources (fun t C => steps t C) (fun C => words C)) := by
  apply UniformPreparedSpec.endpoint_of_kernel _ (fun _ _ _ => ⟨le_rfl,le_rfl⟩)
  intro m d t C ht
  cases d with
  | zero => exact preparedZeroRun t C ht
  | succ r =>
    obtain ⟨D,run⟩ := pos t C ht
    intro w fit u hu
    obtain ⟨v,k,path,fee,_⟩ := run w fit u hu
    exact ⟨v,k,path,fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
