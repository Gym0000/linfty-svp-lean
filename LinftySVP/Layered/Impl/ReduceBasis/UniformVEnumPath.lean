import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick

/-! Execution of one fixed text on a family of completions. Intermediate
memory functions are ghosts. Only the budget is shared between callers. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
universe u

def Path {ι : Type u} (t : Text) (a b : ι → Memory) : Prop :=
  ∃ B : Budget, ∀ w, B.fits w → ∀ j, ∃ k, Steps w t (a j) (b j) k ∧ k≤B.steps

namespace Path
variable {ι : Type u} {a b c : ι → Memory} {t s : Text}

theorem skip (a : ι → Memory) : Path .skip a a :=
  ⟨⟨0,0,0⟩,fun w _ i => ⟨0,Steps.skip w _,le_rfl⟩⟩

theorem seq (f : Path t a b) (g : Path s b c) : Path (.seq t s) a c := by
  obtain ⟨A,h⟩ := f
  obtain ⟨B,q⟩ := g
  refine ⟨A.join B,fun w fit i => ?_⟩
  obtain ⟨k,run,hk⟩ := h w (Budget.fits_join.mp fit).1 i
  obtain ⟨l,endRun,hl⟩ := q w (Budget.fits_join.mp fit).2 i
  exact ⟨_,run.seq endRun,Nat.add_le_add hk hl⟩

theorem run {D P Q} (f : Fragment t D P Q) (a : ι → Memory) (pre : ∀ j, P (a j)) :
    ∃ b, Path t a b ∧ (∀ j, SameOutside D (a j) (b j)) ∧ ∀ j, Q (b j) := by
  obtain ⟨B,h⟩ := f
  choose b k st bd fr out using fun j => h B.window B.fits_window (a j) (pre j)
  refine ⟨b,⟨B,fun w hw j => ?_⟩,fr,out⟩
  obtain ⟨v,l,g,hl,_,_⟩ := h w hw (a j) (pre j)
  exact ⟨l,uniqueMemory g (st j) ▸ g,hl⟩

theorem block (os : Ops) (a : ι → Memory) (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r)
    (fixed : ∀ i j, blockBudget os (a i)=blockBudget os (a j)) :
    Path (Layered.block os) a (fun j => evalBlock os (a j)) := by
  by_cases h : Nonempty ι
  · obtain ⟨i⟩ := h
    exact ⟨blockBudget os (a i),fun w fit j => ⟨os.length,Steps.block os (safeOfFit os _ det _ (fixed i j ▸ fit)),
      (blockBudget_steps ..).symm.le⟩⟩
  · exact ⟨⟨0,0,0⟩,fun _ _ j => (h ⟨j⟩).elim⟩

theorem fragment {D P Q} (spec : SlideMemory.PhysicalRule t D P Q)
    (uniform : ∀ (a : {m : Memory // P m} → Memory), (∀ j, P (a j)) →
      ∃ b, Path t a b) : Fragment t D P Q := by
  let a (j : {m : Memory // P m}) := j.val
  obtain ⟨b,B,run⟩ := uniform a Subtype.property
  refine ⟨B,fun w fit m h => ?_⟩
  obtain ⟨k,st,bd⟩ := run w fit ⟨m,h⟩
  obtain ⟨v,actual,fr,out⟩ := spec m h
  exact ⟨v,k,actual.memory st ▸ st,bd,fr,out⟩

end Path
end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
