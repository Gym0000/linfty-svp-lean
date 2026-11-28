import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterOps
import LinftySVP.Layered.Impl.ReduceBasis.SlidePackedHistory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

structure Low where
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r7 : ℕ
  r8 : ℕ
  r9 : ℕ

def Low.regs (x : Low) := [reg 4 x.r4,reg 5 x.r5,reg 6 x.r6,reg 7 x.r7,reg 8 x.r8,reg 9 x.r9]
def Low.fields (x : Low) (fp first : ℕ) := [field fp first x.r4,field fp (first+1) x.r5,field fp (first+2) x.r6,
  field fp (first+3) x.r7,field fp (first+4) x.r8,field fp (first+5) x.r9]

def saveArea (fp start : ℕ) := insert 155 (Finset.Ico (fp+start) (fp+start+6))
def restoreArea : Finset ℕ := insert 155 (Finset.Ico 4 10)

theorem moveField (fp out src n : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.move out src) (fieldWrites fp out) [reg 3 fp,field fp src n] [field fp out n] := by
  apply beginRule
  apply advance (loadField fp src n 152 hf)
  · slide_read_sources
  · intro i h; slide_intervals
  apply Fragment.weaken (SlideCount.retain (store fp out n 152 (by decide))
    (show ({155,fp+out} : Finset ℕ) ⊆ fieldWrites fp out by intro i h; slide_intervals)
    (fun _ _ _ _ h => h)) _ (fun _ => id)
  intro u h; apply Journal.read h; slide_reads

theorem offsetField (fp out src a n : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.offset out src n) (fieldWrites fp out) [reg 3 fp,field fp src a] [field fp out (a+n)] := by
  let os : Ops := [.const 153 n,.add 152 152 153]
  have act : Rule (Layered.block os) {152,153} [reg 152 a] [reg 152 (a+n)] := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro u v h g; simp [Known,reg] at h g
      simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,Finsupp.update_apply,h,g]
    · intro u h; simp [Known,reg] at h ⊢
      exact ⟨evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]),by
        simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]⟩
  apply beginRule
  slide_step advance (loadField fp src a 152 hf)
  slide_step advance act
  slide_step advance (store fp out (a+n) 152 (by decide))
  exact finishRule (by slide_reads)

def saves (first : ℕ) := (SlideCalls.saved.map fun x => SlideWorkspace.put (first+(x.1-81)) x.2)
def loads (first : ℕ) := (SlideCalls.saved.map fun x => SlideWorkspace.get (first+(x.1-81)) x.2)

macro "slide_save_bounds" : tactic => `(tactic|
  (simp only [saveArea,restoreArea,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "slide_save_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_reads); (· intro _ _; slide_save_bounds)))

theorem saveLow (fp first : ℕ) (x : Low) (hf : 257<fp) :
    Rule (seqs (saves first)) (saveArea fp first) (reg 3 fp::x.regs) (x.fields fp first) := by
  apply beginRule
  slide_save_step advance (store fp first x.r4 4 (by decide))
  slide_save_step advance (store fp (first+1) x.r5 5 (by decide))
  slide_save_step advance (store fp (first+2) x.r6 6 (by decide))
  slide_save_step advance (store fp (first+3) x.r7 7 (by decide))
  slide_save_step advance (store fp (first+4) x.r8 8 (by decide))
  slide_save_step advance (store fp (first+5) x.r9 9 (by decide))
  exact finishRule (by slide_reads)

theorem restoreLow (fp first : ℕ) (x : Low) (hf : 257<fp) :
    Rule (seqs (loads first)) restoreArea (reg 3 fp::x.fields fp first) x.regs := by
  apply beginRule
  slide_fixed_step advance (loadField fp first x.r4 4 hf)
  slide_fixed_step advance (loadField fp (first+1) x.r5 5 hf)
  slide_fixed_step advance (loadField fp (first+2) x.r6 6 hf)
  slide_fixed_step advance (loadField fp (first+3) x.r7 7 hf)
  slide_fixed_step advance (loadField fp (first+4) x.r8 8 hf)
  slide_fixed_step advance (loadField fp (first+5) x.r9 9 hf)
  exact finishRule (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
