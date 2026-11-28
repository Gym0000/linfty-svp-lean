import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

/-- The budget and functional projection are proved independently and identified
on the very same deterministic memory return. -/
theorem sameResult {t D E P Q R} (path : SlideSteps.Fragment t D P R) (spec : PhysicalRule t E P Q) :
    SlideSteps.Fragment t E P Q := by
  obtain ⟨b,go⟩ := path
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,j,s,le,_,_⟩ := go w fit u h
  obtain ⟨v',r,fr,out⟩ := spec u h
  have eq := r.memory s
  exact ⟨v,j,s,le,eq ▸ fr,eq ▸ out⟩

theorem chargeMeter (n old pk : ℕ) :
    Rule MV.charge Bank (literals++[reg 154 n,reg 216 old,reg 217 pk])
      [reg 216 (old+arithmeticFee n),reg 217 (max pk n)] := by
  let P := Known (literals++[reg 154 n,reg 216 old,reg 217 pk])
  let os : Ops := [.add 126 widthArg two,.mul 126 126 126,.mul 126 126 126,.mul 126 126 126,
    .const 127 64,.mul 126 126 127,.add ledger ledger 126]
  let Q (u : Memory) := u 154=(n : ℤ) ∧ u 217=(pk : ℤ) ∧ u 44=0
  have bill : SlideSteps.Fragment (Layered.block os) Bank P Q := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro u v h g
      simp only [P,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at h g
      obtain ⟨_,_,tu,au,ou,_⟩ := h; obtain ⟨_,_,tv,av,ov,_⟩ := g
      simp [os,widthArg,two,ledger,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,au,av,ou,ov,tu,tv]
    · intro u h
      simp only [P,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at h
      obtain ⟨z,_,_,a,_,m⟩ := h
      have fr : SameOutside ({126,127,216} : Finset ℕ) u (evalBlock os u) := evalBlock_frame (by simp [os,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress])
      exact ⟨fr.mono (by decide),(fr 154 (by decide)).trans a,(fr 217 (by decide)).trans m,(fr 44 (by decide)).trans z⟩
  let S (u : Memory) := Q u ∧ u 47=(n : ℤ)-pk
  have diff : SlideSteps.Fragment (op (.sub 47 154 217)) Bank Q S := by
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro u v h g; simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2.1,g.1,g.2.1]
    · intro u h
      have fr := SameOutside.update_singleton u 47 (u 154-u 217)
      refine ⟨by simpa [Named.Op.lower,bank,Op.eval] using fr.mono (by decide : ({47}:Finset ℕ)⊆Bank),?_⟩
      simp [S,Q,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2]
  let Z (_ : Memory) := True
  have select : SlideSteps.Fragment (.ifPos 47 (op (mov 217 154)) .skip) Bank S Z := by
    by_cases good : 0<(n : ℤ)-pk
    · apply Fragment.yes good (fun _ h => h.2)
      apply SlideSwitch.atom (det := by simp [mov,Named.Op.lower])
      · intro u v h g; simp [mov,zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1.1,h.1.2.2,g.1.1,g.1.2.2]
      · intro u h
        exact ⟨by simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
          (SameOutside.update_singleton u 217 (u 154+u 44)).mono (by decide : ({217}:Finset ℕ)⊆Bank),trivial⟩
    · exact Fragment.no good (fun _ h => h.2) (by decide) (fun _ _ => trivial)
        ((SlideSwitch.skip Bank S).weaken (fun _ h => h) (fun _ _ => trivial))
  exact sameResult (bill.seq ((diff.seq select).seq (SlideSwitch.skip Bank Z))) (rawCharge n old pk)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
