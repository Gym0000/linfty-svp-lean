import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallDense

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def debit {m d} (B : Mat m d) (z : Coeff d) :=
  let U := C5.completion z
  let A := applyChange B U
  arithmeticFee (width B + zwidth z + width A + width (C5.block A 1 (d-1)) +
    width (FasterSVP.GDD26.intMatrixRat U))

theorem work_split {m d} (B : Mat m d) (z : Coeff d) :
    let U := C5.completion z
    let T := C5.block (applyChange B U) 1 (d-1)
    (C5.install B z).work = debit B z + (C5.lll T).work + (C5.tidy B (combine U (embed 1 (C5.lll T).out))).work := by
  intro U T
  simp only [C5.install,C5.ArithmeticProof.matRead,Bind.bind,C5.arithmetic,Run.work,List.nil_append,List.map_append,List.sum_append,debit,U,T]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
