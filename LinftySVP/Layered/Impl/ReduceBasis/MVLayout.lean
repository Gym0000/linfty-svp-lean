import LinftySVP.Layered.Impl.ReduceBasis.MVCode
import LinftySVP.Layered.Impl.ReduceBasis.MVTrace
import LinftySVP.Layered.Impl.ReduceBasis.ArrayContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words)

def putAt (s : Words) (p : ℕ) (xs : List ℤ) : Words :=
  (xs.zipIdx).foldl (fun h x => h.insert (p+x.2) x.1) s
def zs {d} (z : Coeff d) := List.ofFn z
def qs (q : ℚ) : List ℤ := [q.num,q.den]
def basisData {m d} (B : Mat m d) := (List.finRange m).flatMap fun i =>
  (List.finRange d).flatMap fun j => qs (B i j)
def pointData {m} (t : Point m) := (List.finRange m).flatMap fun i => qs (t i)

def buffers : Text := block [mov current arena,.add residual current rank,
  .add aux rows rows,.add trial residual aux]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
