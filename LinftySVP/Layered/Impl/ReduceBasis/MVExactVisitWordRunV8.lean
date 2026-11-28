import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitPrefixTransferV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFetchV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds
open private ShortBank.operandCost from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement

def operandBound (X : ℕ) (u : Memory) (i : Instr) := ∀ x∈operands u i, bits x≤X

theorem observed {w t a z k} (st : Steps w t a z k) (cheap : (lowered t).size≤w.hi)
    (quiet : (fragment ctl (lowered t) 0).all ShortBank.quiet=true) :
    let P := fragment ctl (lowered t) 0
    let s : State := ⟨0,a,false,0,0⟩
    ∀ j v, v∈(run P j s).support → v.halted=false → ∀ o, P[v.pc]?=some o →
      WordRAM.Compiler.InstructionBounds w.hi (w.env 0).width v.mem o ∧
      instructionCost v.mem o ≤ w.unit (lowered t).size*k := by
  intro P s
  obtain ⟨e,_,pc,_,path⟩ := st s rfl
  have span := path P rfl (At.self _) (lowered t).size (by simp [s])
  have width : (w.env (lowered t).size).width=(w.env 0).width := by simp [Window.env,max_eq_left cheap]
  have stopped (j : ℕ) (v : State) (reach : v∈(run P j e).support) : v.pc=P.length := by
    apply invariant (I := fun i _ => i=P.length) quiet (by simpa [P,s] using pc) _ j v reach
    intro _ v _ _ out i get; change P[v.pc]?=some i at get; simp [out] at get
  intro j v reach live o fetch
  have before : j<k := by
    by_contra! late
    have later : v∈(run P (k+(j-k)) s).support := by simpa [Nat.add_sub_of_le late] using reach
    rw [run_add,span.run,PMF.pure_bind] at later; simp [stopped _ v later] at fetch
  refine ⟨width ▸ span.prefix j before v reach live o fetch,?_⟩
  have q := List.all_eq_true.mp quiet o (List.mem_of_getElem? fetch)
  have d : o≠.halt ∧ ∀ r, o≠.randBit r := ⟨by rintro rfl; contradiction,by rintro r rfl; contradiction⟩
  let y := deterministicState v o
  have reached : y∈(run P (j+1) s).support := by
    rw [show j+1=j+(1:ℕ) from rfl,run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,reach,by rw [run_one,step_deterministic P v o live fetch d.1 d.2]; simp [y]⟩
  obtain ⟨z,hz⟩ := (run P (k-(j+1)) y).support_nonempty
  have endHit : z∈(run P k s).support := by
    rw [show k=(j+1)+(k-(j+1)) by omega,run_add]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨y,reached,hz⟩
  rw [span.run] at endHit; obtain rfl := (PMF.mem_support_pure_iff _ _).mp endHit
  have cost := (FasterSVP.RAM.run_time_mono _ _ _ _ hz).trans span.time
  change v.time+instructionCost v.mem o≤0+_ at cost; omega

theorem fromMarked {P : Memory → Prop} {t X} (quiet : (fragment ctl (lowered t) 0).all ShortBank.quiet=true)
    (uniform : ∃ w : Window, ∃ fee, (lowered t).size≤w.hi ∧ ∀ u, P u → ∃ z k, Steps w t u z k ∧ k≤fee)
    (mark : ∀ u, P u → ∀ T, ∃ a G, P a ∧ ShortBank.Unread G T a u ∧ ∀ i, bits (a i)≤X ∨ T<bits (a i))
    (inspect : ∀ a, P a → ∀ T, (∀ i, bits (a i)≤X ∨ T<bits (a i)) →
      (∀ j v, v∈(run (fragment ctl (lowered t) 0) j (⟨0,a,false,0,0⟩ : State)).support → v.halted=false →
        ∀ i, (fragment ctl (lowered t) 0)[v.pc]?=some i → instructionCost v.mem i≤T) →
      AtSteps (fragment ctl (lowered t) 0) (Executed.count t a) (⟨0,a,false,0,0⟩ : State) (operandBound X))
    :
    ∀ u, P u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State) (operandBound X) := by
  obtain ⟨w,fee,codeRoom,rule⟩ := uniform
  intro u pre
  let T := w.unit (lowered t).size*fee
  obtain ⟨a,G,entry,pair,initial⟩ := mark u pre T
  obtain ⟨z,k,st,bound⟩ := rule a entry
  obtain ⟨z',j,other,_⟩ := rule u pre
  have tested := inspect a entry T initial (fun j v h live i fetch =>
    ((observed st codeRoom quiet j v h live i fetch).2).trans (Nat.mul_le_mul_left _ bound))
  rw [Executed.of_steps st] at tested
  exact transferAtExecuted quiet st other (Nat.mul_le_mul_left _ bound) pair tested (by
    intro a' n' i rel cost guard
    have eq (p) (h : a' p∈operands a' i) := (rel p).resolve_right (by
      rintro ⟨_,large⟩; have := ShortBank.operandCost a' i _ h; omega)
    cases i <;> simp_all [operandBound,operands])

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
