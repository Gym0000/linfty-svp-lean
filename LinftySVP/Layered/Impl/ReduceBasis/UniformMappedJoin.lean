import LinftySVP.Layered.Impl.ReduceBasis.UniformSupport
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedMeters

/-! The actual mapped-SVP ledger join needs five initialized words, not a
zeroed scratch bank. Its budget precedes all completions of those words. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedJoin
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def Input (old pk x y : ℕ) (u : Memory) : Prop :=
  u 253=(old : ℤ) ∧ u 254=(pk : ℤ) ∧ Ledger u x y ∧ u 44=0

theorem fragment (old pk x y : ℕ) :
    Fragment Mapped.joinCost Mapped.joinWrites (Input old pk x y)
      (fun v => Ledger v (old+x) (max pk y)) := by
  let os : Ops := [.add 216 216 253,.sub 154 254 217]
  let Q (u : Memory) := u 154=(pk : ℤ)-y ∧ u 254=(pk : ℤ) ∧ u 44=0
  have first : Fragment (block os) Mapped.joinWrites (Input old pk x y) Q := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro u v h g
      rcases h with ⟨a,b,⟨c,d⟩,e⟩; rcases g with ⟨f,g,⟨h,i⟩,j⟩
      change u 216=(x : ℤ) at c; change u 217=(y : ℤ) at d
      change v 216=(x : ℤ) at h; change v 217=(y : ℤ) at i
      simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,a,b,c,d,f,g,h,i]
    · intro u h
      have fr : SameOutside ({216,154} : Finset ℕ) u (evalBlock os u) :=
        evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
      refine ⟨fr.mono (by decide),?_,(fr 254 (by decide)).trans h.2.1,(fr 44 (by decide)).trans h.2.2.2⟩
      have hy : u 217=(y : ℤ) := h.2.2.1.2
      simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.2.1,hy]
  have last : Fragment (.ifPos 154 (op (.add 217 254 44)) .skip) Mapped.joinWrites Q (fun _ => True) := by
    by_cases on : 0<(pk : ℤ)-y
    · apply Fragment.yes on (fun _ h => h.1)
      apply SlideSwitch.atom (det := by simp [Named.Op.lower])
      · intro u v h g
        simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2.1,h.2.2,g.2.1,g.2.2]
      · intro u _
        exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using
          ((SameOutside.update_singleton u 217 (u 254+u 44)).mono
            (by decide : ({217}:Finset ℕ)⊆Mapped.joinWrites)),trivial⟩
    · exact Fragment.no on (fun _ h => h.1) (by decide) (fun _ _ => trivial)
        ((SlideSwitch.skip Mapped.joinWrites Q).weaken (fun _ h => h) (fun _ _ => trivial))
  apply SlideMemory.sameResult (first.seq last)
  intro u h
  exact Mapped.join_path old pk x y u h.1 h.2.1 h.2.2.1 h.2.2.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedJoin
