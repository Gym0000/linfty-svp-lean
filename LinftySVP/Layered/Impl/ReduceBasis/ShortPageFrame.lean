import LinftySVP.Layered.Impl.ReduceBasis.ShortPageResources
import LinftySVP.Layered.Impl.ReduceBasis.KernBudget

/-! Explicit resources for initialized frame loads, stores and allocations.
Bounds concern the words read by each instruction, including pointer
arithmetic; no bound is imposed on unused register or heap contents. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem get {T X fp i : ℕ} {z : ℤ} (r : R) (high : 257 < fp)
    (room : fp+i < T) (addr : T.size ≤ X) (wide : bits z ≤ X) :
    Access T X (SlideWorkspace.get i r) (fun u => u 3=(fp : ℤ) ∧ u (fp+i)=z) := by
  apply Access.block _ _ (by simp [SlideWorkspace.getOps,Named.Op.lower])
  intro u h
  have loc : ((fp : ℤ)+i).toNat=fp+i := by omega
  have ne : fp+i≠155 := by omega
  simp [SlideWorkspace.getOps,blockBudget,atomBudget,Budget.join,Named.Op.lower,bank,
    Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,h.1,h.2,loc,ne]
  repeat' apply And.intro
  all_goals first | omega | exact Kern.ab_le (by omega) addr

theorem put {T X fp i : ℕ} {z : ℤ} (r : R) (diff : r.val ≠ 155)
    (high : 257 < fp) (room : fp+i < T) (addr : T.size ≤ X) (wide : bits z ≤ X) :
    Access T X (SlideWorkspace.put i r) (fun u => u 3=(fp : ℤ) ∧ u r.val=z) := by
  apply Access.block _ _ (by simp [SlideWorkspace.putOps,Named.Op.lower])
  intro u h
  simp [SlideWorkspace.putOps,blockBudget,atomBudget,Budget.join,Named.Op.lower,bank,
    Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,h.1,h.2,(by omega),diff]
  repeat' apply And.intro
  all_goals first | omega | exact Kern.ab_le (by omega) addr

theorem literal {T X : ℕ} (r : R) (z : ℤ) (P : Memory → Prop)
    (top : 256 ≤ T) (wide : bits z ≤ X) : Access T X (op (.const r z)) P := by
  intro w ht hx u _
  refine ⟨_,1,Steps.atom (.const r z) (by simp [Named.Op.lower]) ?_⟩
  simpa [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands] using
    And.intro (show r.val < w.hi by omega) (wide.trans hx)

theorem set {T X fp : ℕ} {h : Store} (i n : ℕ) (high : 257 < fp)
    (room : fp+96 ≤ T) (slot : i < 96) (value : n ≤ T) (addr : T.size ≤ X) :
    Access T X (SlideWorkspace.set i n) (SlideFrame.At fp h) := by
  have wn : bits (n : ℤ) ≤ X := Kern.bits_le (by omega) (by exact_mod_cast value) addr
  have first := literal (T := T) 152 (n : ℤ) (SlideFrame.At fp h) (by omega) wn
  have old := SlideSwitch.literal ({152} : Finset ℕ) 152 (n : ℤ) (by decide) (SlideFrame.At fp h)
  have keep : Fragment (op (.const 152 (n : ℤ))) SlideFrame.regs (SlideFrame.At fp h)
      (fun u => SlideFrame.At fp h u ∧ u 152=(n : ℤ)) :=
    SlideCount.retain old (by decide) (fun _ _ hu fr val => ⟨hu.keep (fr.mono (by decide)),val⟩)
  have last := (put (i := i) 152 (by decide) high (by omega) addr wn).weaken
    (P' := fun u => SlideFrame.At fp h u ∧ u 152=(n : ℤ)) (fun _ hu => ⟨hu.1.pointer,hu.2⟩)
  exact first.seq keep last

theorem move {T X fp : ℕ} {h : Store} (dst src n : ℕ) (high : 257 < fp)
    (room : fp+96 ≤ T) (di : dst < 96) (si : src < 96)
    (read : h src=some (n : ℤ)) (value : n ≤ T) (addr : T.size ≤ X) :
    Access T X (SlideWorkspace.move dst src) (SlideFrame.At fp h) := by
  have wn : bits (n : ℤ) ≤ X := Kern.bits_le (by omega) (by exact_mod_cast value) addr
  have first := (get (i := src) 152 high (by omega) addr wn).weaken
    (P' := SlideFrame.At fp h) (fun _ hu => ⟨hu.pointer,hu.values _ _ read⟩)
  have last := (put (i := dst) 152 (by decide) high (by omega) addr wn).weaken
    (P' := fun u => SlideFrame.At fp h u ∧ u 152=(n : ℤ)) (fun _ hu => ⟨hu.1.pointer,hu.2⟩)
  exact first.seq (SlideFrame.get (h := h) 152 (by decide) (by decide) high read) last

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
