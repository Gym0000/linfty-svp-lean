import LinftySVP.Layered.Impl.ReduceBasis.UniformSupport
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterCells
import LinftySVP.Layered.Impl.ReduceBasis.MVPosition

/-! A uniform meter for the actual borrowed-vector register 146, including
the null sentinel. Missing payload at the null address is never read. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformCoeff
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def Input {d} (p : ℕ) (z : Coeff d) (u : Memory) : Prop :=
  Literals u ∧ u 161=(d : ℤ) ∧ u 146=(p : ℤ) ∧ CoeffAt u p z
def area : Finset ℕ := insert 139 (locals 67)
def cellArea : Finset ℕ := insert 139 (insert 63 (insert 65 (locals 50 ∪ integerScratch)))
def cell : Text := seqs [getZ 63 146 61,bitLength 63 65,block SlideMemory.vectorAdd]

theorem keep {d p z u v} (h : @Input d p z u) (fr : SameOutside area u v) : Input p z v :=
  ⟨local_literals (fr.mono (by decide : area⊆locals 140)) h.1,
    (fr 161 (by decide)).trans h.2.1,(fr 146 (by decide)).trans h.2.2.1,
    h.2.2.2.keep (by decide : 140≤257) (fr.mono (by decide))⟩

theorem read {d} (p : ℕ) (z : Coeff d) (j : Fin d) :
    Fragment (getZ 63 146 61) (insert 63 (locals 50))
      (fun u => Input p z u ∧ u 61=(j.val : ℤ)) (fun v => v 63=z j) := by
  let P (u : Memory) := Input p z u ∧ u 61=(j.val : ℤ)
  by_cases hp : p=0
  · subst p
    by_cases hz : z=0
    · subst z
      apply Fragment.no (x := 0) (by decide) (fun _ h => h.1.2.2.1) (by decide)
        (fun u h => by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h)
      exact SlideSwitch.literal (insert 63 (locals 50)) 63 0 (by simp) _
    · refine ⟨⟨0,0,0⟩,fun _ _ u h => ?_⟩
      rcases h.1.2.2.2 with ⟨_,eq⟩|⟨bad,_⟩
      · exact False.elim (hz eq)
      · omega
  · have loc : ((p : ℤ)+j.val).toNat=p+j.val := by omega
    let Q (u : Memory) := P u ∧ 257<p
    have core : Fragment (getZ 63 146 61) (insert 63 (locals 50)) Q (fun v => v 63=z j) := by
      apply Fragment.yes (x := (p : ℤ)) (by omega) (fun _ h => h.1.1.2.2.1)
      apply Fragment.uniformBlock (os := [.add 48 146 61,.load 63 48]) (det := by simp [Named.Op.lower])
      · intro u v a b
        have ne : p+j.val≠48 := by have := a.2; omega
        have va : u (p+j.val)=z j := by
          rcases a.1.1.2.2.2 with h|h; exact False.elim (hp h.1); exact h.2 j
        have vb : v (p+j.val)=z j := by
          rcases b.1.1.2.2.2 with h|h; exact False.elim (hp h.1); exact h.2 j
        simp [blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
          Finsupp.update_apply,a.1.1.2.2.1,b.1.1.2.2.1,a.1.2,b.1.2,loc,ne,va,vb]
      · intro u h
        have ne : p+j.val≠48 := by have := h.2; omega
        have val : u (p+j.val)=z j := by
          rcases h.1.1.2.2.2 with h|h; exact False.elim (hp h.1); exact h.2 j
        refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,locals]),?_⟩
        simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1.2.2.1,h.1.2,loc,ne,val]
    exact core.weaken (fun u h => ⟨h,by rcases h.1.2.2.2 with h|h; exact False.elim (hp h.1); exact h.1⟩) (fun _ => id)

theorem cellRun {d} (p : ℕ) (z : Coeff d) (j : Fin d) (c : ℤ) :
    Fragment cell cellArea (fun u => Input p z u ∧ u 139=c ∧ u 61=(j.val : ℤ))
      (fun u => Input p z u ∧ u 139=c+(z j).natAbs.size+1) := by
  let P (u : Memory) := Input p z u ∧ u 139=c
  let Q (u : Memory) := P u ∧ u 63=z j
  let S (u : Memory) := P u ∧ u 65=((z j).natAbs.size : ℤ)
  let T (u : Memory) := Input p z u ∧ u 139=c+(z j).natAbs.size+1
  have first : Fragment (getZ 63 146 61) cellArea
      (fun u => Input p z u ∧ u 139=c ∧ u 61=(j.val : ℤ)) Q := by
    apply SlideCount.retain ((read p z j).weaken (fun _ h => ⟨h.1,h.2.2⟩) (fun _ => id))
      (by decide : insert 63 (locals 50)⊆cellArea)
    intro u v h fr val
    exact ⟨⟨keep h.1 (fr.mono (by decide)),(fr 139 (by decide)).trans h.2.1⟩,val⟩
  have second : Fragment (bitLength 63 65) cellArea Q S := by
    have met := (SlideMemory.uniformPaid (SlideMeasure.bitMeter 63 65 (z j))).weaken
      (P' := Q) (fun _ h => ⟨h.1.1.1,h.2⟩) (fun _ => id)
    apply SlideCount.retain met (by decide : SlideMeasure.bitsWrites 65⊆cellArea)
    intro u v h fr val
    exact ⟨⟨keep h.1.1 (fr.mono (by decide)),(fr 139 (by decide)).trans h.1.2⟩,val⟩
  have last : Fragment (block SlideMemory.vectorAdd) cellArea S T := by
    have inc := (SlideMemory.vectorDigit (z j) c).weaken (P' := S) (by
      intro u h
      exact ⟨(SlideMemory.scalar_holds ..).mpr h.2,(SlideMemory.scalar_holds ..).mpr h.1.2,
        (SlideMemory.scalar_holds ..).mpr h.1.1.1.2.1,trivial⟩) (fun _ h => (SlideMemory.scalar_holds ..).mp h.1)
    apply SlideCount.retain inc (by decide : ({139} : Finset ℕ)⊆cellArea)
    intro u v h fr val
    exact ⟨keep h.1.1 (fr.mono (by decide)),val⟩
  exact first.seq (second.seq (last.seq (SlideSwitch.skip cellArea T)))

/-- All coefficient words read by the meter are initialized. Its loop
counters, accumulator, and bit-length temporaries need no entry constraints. -/
theorem fragment {d} (p : ℕ) (z : Coeff d) :
    Fragment (coeffWidth 146 139) area (Input p z) (fun v => v 139=(zwidth z : ℤ)) := by
  let f (j : Fin d) : ℤ := (z j).natAbs.size+1
  let val (j : ℕ) : ℤ := 1+LLL.prefSum f j
  let I (j : ℕ) (u : Memory) := Input p z u ∧ u 139=val j
  have init : Fragment (op (.const 139 1)) area (Input p z) (I 0) := by
    apply SlideCount.retain (SlideSwitch.literal {139} 139 1 (by simp) (Input p z)) (by decide)
    intro u v h fr out
    exact ⟨keep h (fr.mono (by decide)),by simpa [val] using out⟩
  have loop := UniformSupport.times 61 62 rank cell d I cellArea (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro j a b fr h
      exact ⟨keep h.1 (fr.mono (by decide)),(fr 139 (by decide)).trans h.2⟩) (by
      intro j
      exact (cellRun p z j (val j.val)).weaken
        (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩) (fun u h => ⟨h.1,by
          simpa [I,val,LLL.sum_step,f,add_assoc] using h.2⟩))
  have narrowed : Fragment (times 61 62 rank cell) area (I 0) (I d) := by
    apply SlideCount.retain (loop.weaken (fun _ h => ⟨h,h.1.2.1,h.1.1.1,h.1.1.2.1⟩) (fun _ => id))
      (by decide : cursors 61 62∪cellArea⊆area)
    intro _ _ _ _ h; exact h
  exact (init.seq (narrowed.seq (SlideSwitch.skip area (I d)))).weaken (fun _ => id)
    (fun _ h => by simpa [val,f,zwidth] using h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformCoeff
