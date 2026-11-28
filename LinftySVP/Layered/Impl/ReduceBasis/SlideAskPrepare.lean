import LinftySVP.Layered.Impl.ReduceBasis.SlideAskOracle

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

structure Layout (m d : ℕ) where
  fp : ℕ
  rp : ℕ
  dst : ℕ
  src : ℕ
  work : ℕ
  high : 257<fp
  frameEnd : fp+96 ≤ work
  input : Buffer fp work src (2*(m*d))
  header : Buffer fp work rp 5
  payload : Buffer fp work dst (d+2*(m*d))
  order : rp+5 ≤ dst
  apart : src+2*(m*d) ≤ dst+d ∨ dst+d+2*(m*d) ≤ src

def enterOps : Ops := [.const 150 0,.add 8 3 150,.add 3 140 150,.add 160 6 150,.add 161 7 150,.add 162 7 7,
  .add 164 5 150,.const 165 0,.const 166 0,.const 167 0,.mul 168 6 162,.add 168 5 168]
def direct : Finset ℕ := {150,8,3,160,161,162,164,165,166,167,168}

private theorem startRegs (fp rp dst p m d : ℕ) :
    Rule (Layered.block enterOps) direct [reg 3 fp,reg 140 rp,reg 4 dst,reg 5 p,reg 6 m,reg 7 d]
      (reg 8 fp::callRegs rp dst p m d++rankRegs p m d) := by
  apply Fragment.uniformBlock (det := by simp [enterOps,Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    obtain ⟨fp₀,rp₀,dst₀,p₀,m₀,d₀⟩ := hu
    obtain ⟨fp₁,rp₁,dst₁,p₁,m₁,d₁⟩ := hv
    simp [enterOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,fp₀,rp₀,p₀,m₀,d₀,fp₁,rp₁,p₁,m₁,d₁]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    obtain ⟨fp₀,rp₀,dst₀,p₀,m₀,d₀⟩ := h
    refine ⟨evalBlock_frame (by simp [direct,enterOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [enterOps,callRegs,rankRegs,SlideMemory.Known,reg,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
      fp₀,rp₀,dst₀,p₀,m₀,d₀]
    ring_nf
    trivial

def prepareTexts (ms ds bs : ℕ) := [SlideWorkspace.move 52 15,SlideWorkspace.addSlot 51 15 ds,
  SlideMatrices.copyMat ms ds bs 51,SlideMatrices.copyMat ms ds bs 11,seqs (saves 88),
  SlideWorkspace.get 14 140,SlideWorkspace.get 52 4,SlideWorkspace.get 11 5,SlideWorkspace.get ms 6,
  SlideWorkspace.get ds 7,Layered.block enterOps]

def inputs {m d} (a : Layout m d) (B : Mat m d) (x : Low) (ms ds bs old pk cnt : ℕ) :=
  [reg 3 a.fp,field a.fp ms m,field a.fp ds d,field a.fp bs a.src,field a.fp 11 a.work,
    field a.fp 12 old,field a.fp 13 pk,field a.fp 14 a.rp,field a.fp 15 a.dst,field a.fp 16 cnt,
    SlideMemory.basis a.src B]++x.regs

def savedData {m d} (a : Layout m d) (B : Mat m d) (x : Low) (ms ds old pk cnt : ℕ) :=
  [reg 8 a.fp,field a.fp ms m,field a.fp ds d,field a.fp 12 old,field a.fp 13 pk,field a.fp 14 a.rp,
    field a.fp 16 cnt,field a.fp 51 (a.dst+d),field a.fp 52 a.dst,SlideMemory.basis (a.dst+d) B]++x.fields a.fp 88

def prepared {m d} (a : Layout m d) (B : Mat m d) (x : Low) (ms ds old pk cnt : ℕ) :=
  callRegs a.rp a.dst a.work m d++(rankRegs a.work m d++[SlideMemory.basis a.work B])++savedData a B x ms ds old pk cnt

def prepArea {m d} (a : Layout m d) := Finset.Ico 3 257 ∪ {a.fp+48,a.fp+51,a.fp+52} ∪
  Finset.Ico (a.fp+88) (a.fp+94) ∪ Finset.Ico (a.dst+d) (a.dst+d+2*(m*d)) ∪ Finset.Ico a.work (a.work+2*(m*d))

macro "ask_prep_bounds" : tactic => `(tactic|
  (simp only [prepArea,direct,saveArea,copyWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "ask_prep_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; ask_prep_bounds)
    | (apply park_plane; intro _ _ _; ask_prep_bounds)))
macro "ask_prep_step " t:term : tactic => `(tactic|
  (apply $t; (· ask_prep_reads); (· intro _ _; ask_prep_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
