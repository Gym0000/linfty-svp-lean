import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameArith

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- Commit one returned numerical child into the parent's persistent ledger.
The two child words come from the same entry memory. -/
theorem collect {fp : ℕ} (hp : 257<fp) (h : Store) (old peak child newPeak : ℕ)
    (opsVal : h 12=some (old : ℤ)) (peakVal : h 13=some (peak : ℤ)) :
    let a := Put h 12 ((old+child : ℕ) : ℤ)
    let b := Put a 13 ((max peak newPeak : ℕ) : ℤ)
    SlideSteps.Fragment (SlideWorkspace.collect 12 13) (area fp)
      (fun u => At fp h u ∧ u 216=(child : ℤ) ∧ u 217=(newPeak : ℤ)) (At fp b) := by
  intro a b
  let P (u : Memory) := At fp h u ∧ u 216=(child : ℤ) ∧ u 217=(newPeak : ℤ)
  let Q (u : Memory) := At fp a u ∧ u 217=(newPeak : ℤ)
  have sub : regs⊆area fp := Finset.subset_union_left
  have load₁ := loadKeep 152 (by decide) (by decide) hp opsVal (fun u => u 216=(child : ℤ) ∧ u 217=(newPeak : ℤ))
    (fun fr h => ⟨(fr 216 (by decide)).trans h.1,(fr 217 (by decide)).trans h.2⟩)
  let before (u : Memory) := At fp h u ∧ (u 216=(child : ℤ) ∧ u 217=(newPeak : ℤ)) ∧ u 152=(old : ℤ)
  have add : SlideSteps.Fragment (op (.add 152 152 216)) (area fp) before
      (fun u => (At fp h u ∧ u 152=((old+child : ℕ) : ℤ)) ∧ u 217=(newPeak : ℤ)) := by
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro u v x y
      simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,x.2.2,y.2.2,x.2.1.1,y.2.1.1]
    · intro u x
      have fr := (SameOutside.refl regs u).update (by decide : 152∈regs) (u 152+u 216)
      refine ⟨by simpa [Named.Op.lower,bank,Op.eval] using fr.mono sub,⟨?_,?_⟩,?_⟩
      · simpa [Op.eval,Named.Op.lower,bank] using x.1.keep fr
      all_goals simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,x.2.1.1,x.2.1.2,x.2.2]
  have notPeak : 217∉area fp := by simp [area,regs,show ctl=256 from rfl]; omega
  have store := (put (fp := fp) (h := h) (i := 12) (z := ((old+child : ℕ) : ℤ)) 152 (by decide) (by decide)).frame
    (fun u => u 217=(newPeak : ℤ)) (fun fr h => (fr _ notPeak).trans h)
  have saved : a 13=some (peak : ℤ) := by simp [a,Put,peakVal]
  have load₂ := loadKeep 152 (by decide) (by decide) hp saved (fun u => u 217=(newPeak : ℤ))
    (fun fr h => (fr 217 (by decide)).trans h)
  let ready (u : Memory) := At fp a u ∧ u 217=(newPeak : ℤ) ∧ u 152=(peak : ℤ)
  let tagged (u : Memory) := Q u ∧ u 153=(newPeak : ℤ)-peak
  have tag : SlideSteps.Fragment (op (.sub 153 217 152)) (area fp) ready tagged := by
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro u v x y; simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,x.2.1,y.2.1,x.2.2,y.2.2]
    · intro u x
      have fr := (SameOutside.refl regs u).update (by decide : 153∈regs) (u 217-u 152)
      refine ⟨by simpa [Named.Op.lower,bank,Op.eval] using fr.mono sub,⟨?_,?_⟩,?_⟩
      · simpa [Named.Op.lower,bank,Op.eval] using x.1.keep fr
      all_goals simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,x.2.1,x.2.2]
  have finish : SlideSteps.Fragment (.ifPos 153 (SlideWorkspace.put 13 MV.peak) .skip) (area fp) tagged (At fp b) := by
    by_cases lt : peak<newPeak
    · apply Fragment.yes (x := (newPeak : ℤ)-peak) (by omega) (fun _ h => h.2)
      have post : b=Put a 13 (newPeak : ℤ) := by simp [b,max_eq_right lt.le]
      rw [post]
      exact (put MV.peak (by decide) (by decide)).weaken (fun _ h => h.1) (fun _ => id)
    · apply Fragment.no (x := (newPeak : ℤ)-peak) (by omega) (fun _ h => h.2)
        (sub (by simp [regs])) (fun _ h => h.control)
      have unchanged : b=a := by
        funext i
        by_cases eq : i=13
        · subst i; simp [b,Put,saved,max_eq_left (Nat.le_of_not_gt lt)]
        · simp [b,Put,eq]
      rw [unchanged]
      exact (SlideSwitch.skip _ _).weaken (fun _ h => h.1.1) (fun _ => id)
  exact load₁.seq (add.seq (store.seq (load₂.seq (tag.seq (finish.seq (SlideSwitch.skip _ _))))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
