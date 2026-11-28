import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (MatrixRoom Buffer field reg basis coeff change Known)
open SlideFrame (Action Bin number)
open ArrayAudit (facts)

def fullChange (p d : ℕ) := p+d*d
def changedBasis (p d : ℕ) := fullChange p d+2*(d*d)
def projectedBasis (p m d : ℕ) := changedBasis p d+2*(m*d)
def tailChange (p m d : ℕ) := projectedBasis p m d+2*(m*(d-1))
def embedded (p m d : ℕ) := tailChange p m d+2*((d-1)*(d-1))

def active {m d} (a : SlidePort.Args m d) (fp : ℕ) : List SlideMemory.Slice :=
  let cp := SlidePort.scratchBase fp a .install
  let bp := SlidePort.basisBase fp
  let zp := SlidePort.coeffBase fp m d
  [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 4 zp,field fp 10 (SlidePort.outputBase fp m d),
    field fp 11 (bufferStart cp m d),field fp 12 0,field fp 13 0,field fp 14 (SlidePort.descBase fp m d),
    field fp 15 (SlidePort.dataBase fp a .install),field fp 16 0,field fp 18 (d-1),field fp 20 (fullChange cp d),
    field fp 21 (changedBasis cp d),field fp 22 (projectedBasis cp m d),field fp 23 (tailChange cp m d),
    field fp 24 (embedded cp m d),field fp 41 1,basis bp a.basis,coeff zp a.coeff,
    change (fullChange cp d) (C5.completion a.coeff)]

private theorem reads {m d} (a : SlidePort.Args m d) (fp : ℕ) {v : Memory}
    (frame : SlideFrame.At fp ((SlideFrame.actions allocations).eval (SlidePort.fields fp a .install)) v)
    (B : Data (SlideWire.word a.basis) (SlidePort.basisBase fp) v)
    (z : Data a.coeff (SlidePort.coeffBase fp m d) v)
    (U : Data (SlideWire.word (SlideWire.changeGrid (C5.completion a.coeff)))
      (fullChange (SlidePort.scratchBase fp a .install) d) v) : Known (active a fp) v := by
  let cp := SlidePort.scratchBase fp a .install
  let orig := SlidePort.fields fp a .install
  have rows : orig 0=some (m : ℤ) := rfl
  have dim : orig 1=some (d : ℤ) := rfl
  have next : orig 11=some (cp : ℤ) := rfl
  have adr := addresses m d cp rows dim next
  simp only [active,SlideMemory.known_cons,SlideMemory.known_nil,and_true,field,reg,SlideMemory.scalar_holds]
  refine ⟨frame.pointer,frame.values _ _ adr.1,frame.values _ _ adr.2.1,frame.values _ _ rfl,
    frame.values _ _ rfl,frame.values _ _ rfl,frame.values _ _ adr.2.2.2.2.2.2,frame.values _ _ rfl,
    frame.values _ _ rfl,frame.values _ _ rfl,frame.values _ _ rfl,frame.values _ _ rfl,
    frame.values _ _ adr.2.2.2.1,frame.values _ _ adr.2.2.2.2.2.1,?_,?_,?_,?_,frame.values _ _ rfl,B,z,U⟩
  all_goals
    apply frame.values
    change (SlideFrame.actions allocations).eval orig _=_
    simp [allocations,SlideFrame.actions,SlideFrame.beginAction,SlideFrame.matrix,SlideFrame.compactSquare,
      SlideFrame.allocate,Action.eval,Put,Bin.natValue,number,rows,dim,next,
      changedBasis,projectedBasis,tailChange,embedded,fullChange,cp]
    simp (disch := positivity) only [max_eq_left]

theorem denseActive {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    Paid (seqs denseTexts) (denseArea fp (SlidePort.scratchBase fp a .install) d)
      (Represents (facts (SlidePort.seed fp a .install))) (Known (active a fp)) (denseFee a.coeff) :=
  (denseFromSeed a fp hp).widen (fun _ => id) (fun _ h => reads a fp h.1 h.2.1 h.2.2.1 h.2.2.2) le_rfl

theorem seedRoom {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    fp+96 ≤ SlidePort.basisBase fp ∧
    SlidePort.basisBase fp+2*(m*d) ≤ SlidePort.coeffBase fp m d ∧
    SlidePort.coeffBase fp m d+d ≤ SlidePort.outputBase fp m d ∧
    SlidePort.outputBase fp m d+2*(d*d) ≤ SlidePort.scratchBase fp a .install := by
  refine ⟨le_rfl,?_,le_rfl,?_⟩
  · dsimp [SlidePort.coeffBase,SlidePort.changeBase]; omega
  · dsimp [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.Entry.slots]; omega

theorem offsets (p m d : ℕ) :
    p+d*d=fullChange p d ∧ fullChange p d+2*(d*d)=changedBasis p d ∧
    changedBasis p d+2*(m*d)=projectedBasis p m d ∧ projectedBasis p m d+2*(m*(d-1))=tailChange p m d ∧
    tailChange p m d+2*((d-1)*(d-1))=embedded p m d ∧ embedded p m d+2*(d*d)=bufferStart p m d :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
