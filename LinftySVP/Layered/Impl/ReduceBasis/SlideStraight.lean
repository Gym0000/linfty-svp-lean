import LinftySVP.Layered.Impl.ReduceBasis.SlideSteps

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
open Algorithm Structured Kit ArrayKernel

def atomBudget (i : Instr) (m : Memory) : Budget :=
  ⟨1,(memoryAddresses m i).toFinset.sup (·+1),(operands m i).toFinset.sup bits⟩

noncomputable def blockBudget : Ops → Memory → Budget
  | [],_ => ⟨0,0,0⟩
  | i::is,m =>
    let op := i.lower bank 0
    (atomBudget op.instruction m).join (blockBudget is (op.eval m false))

theorem safeOfFit (os : Ops) (m : Memory) (det : ∀ i∈os, ∀ r, i.lower bank 0≠.fairBit r)
    (w : Window) (fit : (blockBudget os m).fits w) : safeBlock w os m := by
  induction os generalizing m with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
    refine ⟨det i (by simp),⟨?_,?_⟩,ih _ (fun j mem => det j (by simp [mem])) rest⟩
    · intro a ha
      exact Nat.lt_of_succ_le ((Finset.le_sup (f := fun x : ℕ => x+1) (List.mem_toFinset.mpr ha)).trans cap)
    · intro z hz
      exact (Finset.le_sup (f := bits) (List.mem_toFinset.mpr hz)).trans width

@[simp] theorem blockBudget_steps (os : Ops) (m : Memory) : (blockBudget os m).steps=os.length := by
  induction os generalizing m with
  | nil => rfl
  | cons i is ih => simp [blockBudget,Budget.join,atomBudget,ih,Nat.add_comm]

/-- All completions with the same physical read trace have one input budget.
The assertion may be strengthened by unrelated framed data. -/
theorem Fragment.uniformBlock (os : Ops) (D : Finset ℕ) (P Q : Memory → Prop)
    (det : ∀ i∈os, ∀ r, i.lower bank 0≠.fairBit r)
    (agree : ∀ m v, P m → P v → blockBudget os m=blockBudget os v)
    (effect : ∀ m, P m → SameOutside D m (evalBlock os m) ∧ Q (evalBlock os m)) :
    Fragment (block os) D P Q := by
  classical
  by_cases existsInput : ∃ m, P m
  · obtain ⟨m,h⟩ := existsInput
    refine ⟨blockBudget os m,fun w fit v hv => ?_⟩
    have safe := safeOfFit os v det w (agree m v h hv ▸ fit)
    exact ⟨_,_,Steps.block os safe,(blockBudget_steps os m).symm.le,effect v hv⟩
  · exact ⟨⟨0,0,0⟩,fun _ _ u hu => False.elim (existsInput ⟨u,hu⟩)⟩

theorem Fragment.frame {t D P Q} (f : Fragment t D P Q) (S : Memory → Prop)
    (stable : ∀ {u v}, SameOutside D u v → S u → S v) :
    Fragment t D (fun m => P m ∧ S m) (fun m => Q m ∧ S m) := by
  obtain ⟨b,run⟩ := f
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bd,fr,hq⟩ := run w fit u h.1
  exact ⟨v,k,st,bd,fr,hq,stable fr h.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
