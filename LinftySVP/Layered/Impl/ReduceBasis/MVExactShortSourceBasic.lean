import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceProtected
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBasicPhase

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank C5
open ArrayAudit (facts)
open private ShortBank.memMoved ShortBank.basicQuiet from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBasicPhase

/-- All actual indirect basic accesses avoid the displaced registers, including
accesses inside the prepared kernel and registers the child restores before return. -/
theorem basicFixed {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (p : ℕ) (hp : 257<p) (u : Memory)
    (pre : Represents (facts (Rank.seed p B)) u) :
    AtSteps (fragment ctl (lowered Mapped.basicCode) 0) (Executed.count Mapped.basicCode u)
      (⟨0,u,false,0,0⟩ : State) indirect := by
  obtain ⟨b,run⟩ := basic_of_endpoint rb p B ad hp
  have no (key : ℕ) (bad : key ∈ moved) :
      AtSteps (fragment ctl (lowered Mapped.basicCode) 0) (Executed.count Mapped.basicCode u)
        (⟨0,u,false,0,0⟩ : State) (pointerOutside key) := by
    apply pointerOutside_of_frame key pre _ ShortBank.basicQuiet
    · refine ⟨b,fun a ha => ?_⟩
      obtain ⟨z,k,st,bd,_⟩ := run b.window b.fits_window a ha
      obtain ⟨v,sem,frame,_⟩ := Mapped.basic_return p hp B a ha
      have eq : v=z := (sem.memory st).symm
      subst v
      refine ⟨z,k,st,bd,?_⟩
      rcases Finset.mem_union.mp bad with lo|hole
      · have bound := @Mapped.basic_heap p m d
        simp only [Finset.mem_Ico] at lo
        exact frame _ (by simp [MVTrace.Area.cells]; omega)
      · apply basic_controls_of_prepared rb B p hp _ ha st key hole
        let fp := Mapped.frame p m d
        let t := Mapped.preparedBase fp d
        have room := Mapped.basicRoom p m d hp
        have h₁ := room.uHigh
        have h₂ := room.changeEnd
        change KeepsControls Pick.prepared (PreparedInput B (lll B) fp
          (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0)
        intro w a' z' k' input step i hit
        exact shell_prepared_controls (applyChange B (lll B).out) t (by (change 257<fp+2+3*d; omega)) input.2 step i hit
    · intro v i z hit
      have lo : key≤24 := by by_contra! hi; exact (ShortBank.memMoved _).1 bad (ConditionBank.high hi)
      by_cases eq : i=key
      · subst i; rw [Condition.seed_gap B hp (by omega) (Or.inl (by omega))] at hit; contradiction
      · simpa [Finsupp.update_apply,eq] using pre i z hit
  intro j hj x hx live i fetch
  have det := List.all_eq_true.mp ShortBank.basicQuiet i (List.mem_of_getElem? fetch)
  cases i with
  | load d p | store p d =>
    by_contra bad
    exact (no _ ((ShortBank.memMoved _).2 bad) j hj x hx live _ fetch) rfl
  | randBit _ | halt => contradiction
  | _ => trivial

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
