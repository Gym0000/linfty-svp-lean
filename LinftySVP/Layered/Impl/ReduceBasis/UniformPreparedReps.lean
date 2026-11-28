import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerDone
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepresentatives

/-! The representatives kernel `Layer.representatives` with a budget fixed
before the completion, reduced to three kernel premises: `Layer.prepare`
(layout, matrix meter, Gram height, outer selection), the layer loop
`Layer.loop` and the table collection `Enum.collect`. The capacity power,
the table clearing `Slots.clear`, the fixed charge and the loop entry are
proved here. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedReps
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick UniformPreparedVector
open MV.Layer (Base Frame prepare capacity index remaining childArena outerWidth repsWrites repsRegs scratch prepareRegs
  prepareHeap loopWrites loopRegs end_bounds)
set_option linter.unusedSimpArgs false

/-- Clearing the slot tags: each step computes one tag address and stores zero. -/
theorem clearU (p d n : ℕ) (hp : 257 < p) (P : Memory → Prop) (tb : ∀ u, P u → u table.val=(p : ℤ))
    (rk : ∀ u, P u → u rank.val=(d : ℤ)) (num : ∀ u, P u → u slots.val=(n : ℤ)) (lit : ∀ u, P u → Literals u) :
    Fragment Slots.clear (Slots.clearRegs ∪ Slots.tagCells p d n) P (fun u => Slots.At (Array.replicate n none : Table d) p u) := by
  let W : Finset ℕ := {48,150} ∪ Slots.tagCells p d n
  let J (_ : ℕ) (u : Memory) := u 186=(p : ℤ) ∧ u 161=(d : ℤ) ∧ Literals u
  have regOut (k : ℕ) (hk : k < 257) (n48 : k≠48) (n150 : k≠150) : k∉W := by
    intro hit
    rcases Finset.mem_union.mp hit with h|h
    · simp at h; omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; simp [Slots.atIndex] at hk; omega
  have keepJ {k a b} (h : J k a) {E : Finset ℕ} (e : ∀ x∈E, x∈W ∨ x=148 ∨ x=149 ∨ x=256) (fr : SameOutside E a b) : J k b := by
    have out (x : ℕ) (hx : x < 257) (a1 : x≠48) (a2 : x≠150) (a3 : x≠148) (a4 : x≠149) (a5 : x≠256) : x∉E := by
      intro hit; rcases e x hit with h|h|h|h
      · exact regOut x hx a1 a2 h
      · exact a3 h
      · exact a4 h
      · exact a5 h
    exact ⟨(fr 186 (out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.1,
      (fr 161 (out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.2.1,
      ⟨(fr 44 (out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.2.2.1,
        (fr 45 (out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.2.2.2.1,
        (fr 46 (out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.2.2.2.2⟩⟩
  have step (j : Fin n) : Fragment (seqs [Slots.entry 150 148,op (.store 150 zero)]) W
      (fun u => J j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (J (j.val+1)) := by
    let k := Slots.atIndex p d j.val
    let P1 (u : Memory) := J j.val u ∧ u 150=(k : ℤ)
    have e1 : Fragment (Slots.entry 150 148) W
        (fun u => J j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) P1 := by
      have core : Fragment (Slots.entry 150 148) {48,150}
          (fun u => J j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (fun u => u 150=(k : ℤ)) := by
        apply UniformSupport.block (det := by simp [Named.Op.lower])
        · intro x y hx hy
          simp [addr,rank,one,table,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
            operands,Finsupp.update_apply,hx.1.1,hy.1.1,hx.1.2.1,hy.1.2.1,hx.2.1,hy.2.1,hx.2.2.2,hy.2.2.2]
        · intro x h
          exact Slots.entry_path p d j.val x 150 148 (by decide) h.1.1 h.1.2.1 h.2.1 h.2.2.2
      apply SlideCount.retain core Finset.subset_union_left
      intro x y h fr out
      exact ⟨keepJ (k := j.val) h.1 (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [W]) fr,out⟩
    have e2 : Fragment (op (.store 150 zero)) W P1 (J (j.val+1)) := by
      have core : Fragment (op (.store 150 zero)) {k} P1 (fun _ => True) := by
        apply SlideSwitch.atom (det := by simp [Named.Op.lower])
        · intro x y hx hy
          have kk : ((k : ℤ)).toNat=k := by simp
          simp [zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hx.2,hy.2,kk,hx.1.2.2.1,hy.1.2.2.1]
        · intro x h
          refine ⟨?_,trivial⟩
          have kk : ((x 150).toNat)=k := by rw [h.2]; simp
          simpa [zero,Named.Op.lower,bank,Op.eval,kk] using
            (SameOutside.refl ({k} : Finset ℕ) x).update (Finset.mem_singleton_self k) (x 44)
      apply SlideCount.retain core (by
        intro z hz; simp at hz; subst hz
        exact Finset.mem_union_right _ (Slots.tag_mem (n := n) j))
      intro x y h fr _
      exact keepJ (k := j.val) h.1 (by intro z hz; simp at hz; subst hz; exact Or.inl (Finset.mem_union_right _ (Slots.tag_mem j))) fr
    exact e1.seq (e2.seq (SlideSwitch.skip W _))
  have loop := UniformSupport.times 148 149 slots _ n J W (by decide) (by decide) (by decide) (by decide)
    (regOut _ (by decide) (by decide) (by decide)) (regOut _ (by decide) (by decide) (by decide))
    (regOut _ (by decide) (by decide) (by decide))
    (fun j a b fr h => keepJ (k := j) h (by
      intro z hz; simp only [cursors,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))) fr) step
  have path : Fragment Slots.clear (Slots.clearRegs ∪ Slots.tagCells p d n) P (fun _ => True) := by
    apply SlideCount.retain (loop.weaken (fun u h => ⟨⟨tb u h,rk u h,lit u h⟩,num u h,(lit u h).1,(lit u h).2.1⟩)
      (fun _ _ => trivial)) (by
        intro z hz
        simp only [Finset.mem_union,W,cursors,Slots.clearRegs,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
        rcases hz with h|(h|h) <;> simp_all <;> tauto)
    intro _ _ _ _ _; trivial
  exact (both path (fun u h => Slots.clear_path p d n u hp (tb u h) (rk u h) (num u h) (lit u h))).weaken (fun _ => id)
    (fun _ h => h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedReps
