import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallProjection
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit C5 MV SlideSteps
open SlideMemory (Journal Known Meter reg field basis coeff change)
open FasterSVP.GDD26 (intMatrixRat)
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def installed {m d} (a : SlidePort.Args m d) := C5.completion a.coeff
def shifted {m d} (a : SlidePort.Args m d) := C5.applyChange a.basis (installed a)
def tailBasis {m d} (a : SlidePort.Args m d) := C5.block (shifted a) 1 (d-1)
def finalChange {m d} (a : SlidePort.Args m d) := combine (installed a) (embed 1 (C5.lll (tailBasis a)).out)

def meters {m d} (a : SlidePort.Args m d) (fp : ℕ) : List Meter :=
  let cp := SlidePort.scratchBase fp a .install
  [.matrix 0 1 2 (SlidePort.basisBase fp) a.basis,.vector 1 4 (SlidePort.coeffBase fp m d) a.coeff,
    .matrix 0 1 21 (changedBasis cp d) (shifted a),.matrix 0 18 22 (projectedBasis cp m d) (tailBasis a),
    .matrix 1 1 20 (fullChange cp d) (SlideWire.changeGrid (installed a))]
def measureArg {m d} (a : SlidePort.Args m d) :=
  width a.basis+zwidth a.coeff+width (shifted a)+width (tailBasis a)+width (intMatrixRat (installed a))

theorem meters_sum {m d} (a : SlidePort.Args m d) (fp : ℕ) : ((meters a fp).map Meter.amount).sum=measureArg a := by
  have eq : SlideWire.changeGrid (installed a)=(intMatrixRat (installed a)).transpose := rfl
  simp [meters,Meter.amount,measureArg,eq,LLL.transpose_width,Nat.add_assoc]

def meterText := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideCalls.coeffSize 1 4,SlideCalls.basisSize 0 1 21,
  SlideCalls.basisSize 0 18 22,SlideCalls.basisSize 1 1 20]
def afterMeter {m d} (a : SlidePort.Args m d) (fp : ℕ) :=
  (Journal.entry (projected a fp)).write (SlideMemory.feeWrites fp)
    [field fp 12 (arithmeticFee (measureArg a)),field fp 13 (measureArg a)]

theorem install_model {m d} (a : SlidePort.Args m d) :
    let T := C5.lll (tailBasis a)
    let R := C5.tidy a.basis (finalChange a)
    C5.install a.basis a.coeff=⟨R.out,arithmeticFee (measureArg a)+T.localOps+R.localOps,[],max (max (measureArg a) T.peak) R.peak⟩ := by
  intro T R
  simp only [C5.install,C5.ArithmeticProof.matRead,Bind.bind,C5.arithmetic,LLL.calls_nil,SlideHistory.tidy_calls,List.nil_append,
    measureArg,installed,shifted,tailBasis,finalChange,T,R,Nat.add_assoc,sup_assoc]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
