import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlidePhysicalRule

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def literals := [reg 44 0,reg 45 1,reg 46 2]
def literalWrites : Finset ℕ := {44,45,46}
def basicWrites : Finset ℕ := {155,160,161,164}

theorem setRegs : Rule MV.constants literalWrites [] literals := by
  apply Fragment.uniformBlock (os := [.const 44 0,.const 45 1,.const 46 2]) (det := by simp [Named.Op.lower])
  · intros; rfl
  · intro u _
    refine ⟨evalBlock_frame (by simp [literalWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [literals,Known,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

theorem addReg (r a b : R) (x y : ℕ) :
    Rule (op (.add r a b)) {r.val} [reg a.val x,reg b.val y] [reg r.val (x+y)] := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro u v h k; simp [Known,reg] at h k
    simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2,k.1,k.2]
  · intro u h
    simp [Known,reg] at h
    exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using (SameOutside.update_singleton u r.val (u a.val+u b.val)),
      (scalar_holds ..).mpr (by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]),trivial⟩

theorem litReg (r : R) (n : ℕ) : Rule (op (.const r (n : ℤ))) {r.val} [] [reg r.val n] := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intros; rfl
  · intro u _
    exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using (SameOutside.update_singleton u r.val (n : ℤ)),
      (scalar_holds ..).mpr (by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply]),trivial⟩

theorem loadBasic (fp ms ds ps m d p : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.basic ms ds ps) basicWrites (params fp ms ds ps m d p) [reg 160 m,reg 161 d,reg 164 p] := by
  apply beginRule
  apply advance (loadField fp ms m 160 hf)
  · slide_read_sources
  · decide
  slide_fixed_step advance (loadField fp ds d 161 hf)
  slide_fixed_step advance (loadField fp ps p 164 hf)
  exact finishRule (by slide_reads)

theorem setField (fp slot n : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.set slot n) (fieldWrites fp slot) [reg 3 fp] [field fp slot n] := by
  apply beginRule
  apply advance (litReg 152 n)
  · slide_read_sources
  · simp [fieldWrites,SlideDescriptors.bank]
  apply Fragment.weaken (store fp slot n 152 (by decide) |> fun f => SlideCount.retain f
    (show ({155,fp+slot} : Finset ℕ)⊆fieldWrites fp slot by intro i hi; simp [fieldWrites,SlideDescriptors.bank] at *; omega)
    (fun _ _ _ _ h => h)) _ (fun _ => id)
  intro u pre
  apply Journal.read pre
  slide_reads

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· slide_reads); (· intro i hi; simp [fieldWrites,SlideDescriptors.bank] at *; omega)))
theorem addField (fp os a b x y : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.addSlot os a b) (fieldWrites fp os)
      [reg 3 fp,field fp a x,field fp b y] [field fp os (x+y)] := by
  apply beginRule
  apply advance (loadField fp a x 152 hf)
  · slide_read_sources
  · intro i hi; simp [fieldWrites,SlideDescriptors.bank] at *; omega
  stp advance (loadField fp b y 153 hf)
  apply advance (addReg 152 152 153 x y)
  · slide_reads
  · simp [fieldWrites,SlideDescriptors.bank]
  stp advance (store fp os (x+y) 152 (by decide))
  exact finishRule (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
