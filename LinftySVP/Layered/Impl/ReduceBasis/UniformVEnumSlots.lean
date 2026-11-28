import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumControl
import LinftySVP.Layered.Impl.ReduceBasis.MVPopLocated

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem Path.post {ι : Type*} {t} {a b : ι → Memory} (f : Path t a b) {Q : ι → Memory → Prop}
    (spec : ∀ j, ∃ v, Physical t (a j) v ∧ Q j v) (j : ι) : Q j (b j) := by
  obtain ⟨v,ph,h⟩ := spec j
  obtain ⟨B,run⟩ := f
  obtain ⟨_,st,_⟩ := run B.window B.fits_window j
  exact ph.memory st ▸ h

theorem scalarU (t : Text) (xs : List (ℕ × ℤ)) {D P Q}
    (ok : (Scalar.check t (xs.map Prod.fst).toFinset).isSome=true)
    (pre : ∀ m, P m → Regs xs m) (spec : SlideMemory.PhysicalRule t D P Q) : Fragment t D P Q :=
  Path.fragment spec (fun a h => scalarPath t xs a ok (fun j => pre _ (h j)))

theorem slotEntryU (dst idx : R) (p d i : ℕ) (hi : idx.val≠48) :
    Fragment (Slots.entry dst idx) {48,dst.val}
      (fun m => m table.val=(p : ℤ) ∧ m rank.val=(d : ℤ) ∧ m idx.val=(i : ℤ) ∧ m 45=1)
      (fun v => v dst.val=(Slots.atIndex p d i : ℤ)) := by
  apply UniformSupport.block (os := [.add addr rank one,.mul addr idx addr,.add dst table addr])
    (det := by simp [Named.Op.lower])
  · intro a b ha hb
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,addr,hi,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2.1,hb.2.2.1,show one.val=45 from rfl,
      ha.2.2.2,hb.2.2.2]
  · intro a h
    exact Slots.entry_path p d i a dst idx hi h.1 h.2.1 h.2.2.1 h.2.2.2

theorem loadU (dst src : R) (p : ℕ) (z : ℤ) :
    Fragment (op (.load dst src)) {dst.val} (fun a => a src.val=(p : ℤ) ∧ a p=z)
      (fun b => b dst.val=z) := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro a b h g
    simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2,g.2]
  · intro a h
    simp [Named.Op.lower,bank,Op.eval,h.1,h.2]
    exact (SameOutside.refl _ _).update (by simp) _

theorem storeU (dst src : R) (p : ℕ) (z : ℤ) :
    Fragment (op (.store dst src)) {p} (fun a => a dst.val=(p : ℤ) ∧ a src.val=z)
      (fun b => b p=z) := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro a b h g
    simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2,g.2]
  · intro a h
    simp [Named.Op.lower,bank,Op.eval,h.1,h.2]
    exact (SameOutside.refl _ _).update (by simp) _

/-- A selected table entry has a unique physical address even if several
slots contain the same coefficient vector. -/
def popped {d} (base : ℕ) : Pop.Best d → ℕ
  | none => 0
  | some (j,_,_) => Slots.atIndex base d j+1

theorem popped_at {d n p} {a : Memory} {x : Pop.Best d} (sel : Pop.Selected a x)
    (loc : Pop.Located p d n a) : a Pop.winner.val=(popped p x : ℤ) := by
  cases x with
  | none => exact sel
  | some v =>
    obtain ⟨i,q,z⟩ := v
    obtain ⟨ix,_,sp,hi,ptr,_⟩ := sel
    rcases loc with no|⟨j,ji,jp⟩
    · omega
    · have eq : j.val=i := by exact_mod_cast ji.symm.trans ix
      simpa only [popped,eq] using jp

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
