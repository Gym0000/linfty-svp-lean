import LinftySVP.Layered.Impl.ReduceBasis.MVConditionRestoreV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionShortRenamedV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps ConditionBank

def restoreWrites : Finset ℕ := {14,15,16,17,18,19,24,150,151,155}

private def Restoring (p : ℕ) (saved : Fin 7 → ℤ) (k : ℕ) (u : Memory) :=
  u 151 = (p : ℤ) ∧ (∀ i : Fin 7, u (p+i.val) = saved i) ∧
    ∀ i : Fin 7, i.val < k → u (number (3+i.val)) = saved i

private theorem control_low (i : Fin 7) : number (3+i.val) ≤ 24 := by
  fin_cases i <;> decide

private theorem control_in (i : Fin 7) : number (3+i.val) ∈ restoreWrites := by
  fin_cases i <;> decide

private theorem restore_first (p : ℕ) (hp : 257 < p) (saved : Fin 7 → ℤ) :
    Fragment (code (block restoreHead)) restoreWrites
      (fun u => u 14 = ((p+7 : ℕ) : ℤ) ∧ ∀ i : Fin 7, u (p+i.val) = saved i)
      (Restoring p saved 1) := by
  change Fragment (block [.const 150 7,.sub 151 14 150,.load 14 151]) _ _ _
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v a b
    simp (disch := omega) [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,a.1,b.1,(by simpa using a.2 0),(by simpa using b.2 0)]
  · intro u h
    let os : Ops := [.const 150 7,.sub 151 14 150,.load 14 151]
    have fr : SameOutside ({14,150,151} : Finset ℕ) u (evalBlock os u) :=
      evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨fr.mono (by decide),?_,?_,?_⟩
    · simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1]
    · intro i; exact (fr _ (by simp; omega)).trans (h.2 i)
    · intro i hi
      have iz : i = 0 := Fin.ext (by omega)
      subst i
      simp (disch := omega) [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        h.1,(by simpa using h.2 0),number,show p ≠ 151 by omega,show p ≠ 150 by omega]

private def rawReg (i : Fin 6) : R := ⟨4+i.val,by omega⟩

private theorem restore_one (p : ℕ) (hp : 257 < p) (saved : Fin 7 → ℤ) (i : Fin 6) :
    Fragment (code (ConditionProgram.peek (i.val+1) (rawReg i))) restoreWrites
      (Restoring p saved (i.val+1)) (Restoring p saved (i.val+2)) := by
  let j : Fin 7 := ⟨i.val+1,by omega⟩
  let r : R := slot (rawReg i)
  have reg : r.val = number (3+j.val) := by simp [r,slot,rawReg,j]; congr 1; omega
  have low : r.val ≤ 24 := reg ▸ control_low j
  let os : Ops := [.const 155 (i.val+1),.add 155 151 155,.load r 155]
  change Fragment (block os) _ _ _
  have loc : ((p : ℤ)+(i.val+1)).toNat = p+i.val+1 := by omega
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro u v a b
    have au : u (p+i.val+1) = saved j := by simpa [j,Nat.add_assoc] using a.2.1 j
    have bv : v (p+i.val+1) = saved j := by simpa [j,Nat.add_assoc] using b.2.1 j
    simp (disch := omega) [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,a.1,b.1,loc,au,bv]
  · intro u h
    have fr : SameOutside ({155,r.val} : Finset ℕ) u (evalBlock os u) :=
      evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have sub : ({155,r.val} : Finset ℕ) ⊆ restoreWrites := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · decide
      · exact (Finset.mem_singleton.mp ha) ▸ (reg ▸ control_in j)
    refine ⟨fr.mono sub,(fr _ (by simp; omega)).trans h.1,?_,?_⟩
    · intro k; exact (fr _ (by simp; omega)).trans (h.2.1 k)
    · intro k hk
      by_cases eq : k = j
      · subst k
        have val : u (p+i.val+1) = saved j := by simpa [j,Nat.add_assoc] using h.2.1 j
        rw [←reg]
        simp (disch := omega) [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,loc,val,
          show p+i.val ≠ 154 by omega]
      · have ne : number (3+k.val) ≠ r.val := by
          rw [reg]
          intro e
          have e' := congrArg number e
          rw [twice,twice] at e'
          exact eq (Fin.ext (by omega))
        have kl := control_low k
        exact (fr _ (by simp [ne]; omega)).trans (h.2.2 k (by (have nz : k.val ≠ i.val+1 := fun e => eq (Fin.ext e); omega)))

/-- A single budget chosen before any completion of the child memory.
All seven physical controls are restored in at most 21 real instructions. -/
theorem restore_uniform (p : ℕ) (hp : 257 < p) (saved : Fin 7 → ℤ) :
    Paid (code (seqs restoreParts)) restoreWrites
      (fun u => u 14 = ((p+7 : ℕ) : ℤ) ∧ ∀ i : Fin 7, u (p+i.val) = saved i)
      (fun v => ∀ i : Fin 7, v (number (3+i.val)) = saved i) 21 := by
  have path := (restore_first p hp saved).seq ((restore_one p hp saved 0).seq
    ((restore_one p hp saved 1).seq ((restore_one p hp saved 2).seq
    ((restore_one p hp saved 3).seq ((restore_one p hp saved 4).seq
    ((restore_one p hp saved 5).seq (SlideSwitch.skip restoreWrites (Restoring p saved 7))))))))
  have actual : Fragment (code (seqs restoreParts)) restoreWrites
      (fun u => u 14 = ((p+7 : ℕ) : ℤ) ∧ ∀ i : Fin 7, u (p+i.val) = saved i)
      (fun v => ∀ i : Fin 7, v (number (3+i.val)) = saved i) :=
    path.weaken (fun _ h => h) (fun _ h i => h.2.2 i i.isLt)
  exact SlideStraightCost.paid actual (by rfl)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
