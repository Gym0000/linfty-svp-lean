import LinftySVP.Layered.Impl.Build.NodeEntry
import LinftySVP.Layered.Impl.Build.RightCore
import LinftySVP.Layered.Impl.Gamma.Arithmetic

/-! Compute the canonical right-child vector on the real shared offset. The signed
matrix, RHS, Gram matrix, scaled adjugate and its products occupy the returned child
window. The source vectors and the destination stay in the active DFS page. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Controller
open Algorithm Structured Model Kit

open private Candidate.IntegerPreimage.multiplyDenominators Candidate.IntegerPreimage.scaleArray
  from LinftySVP.Layered.Impl.Candidate

private def rhsStep : Ops := [.load 199 194,.add 202 194 150,.load 202 202,.ediv 202 186 202,
  .mul 199 199 202,.load 200 195,.add 202 195 150,.load 202 202,.ediv 202 186 202,
  .mul 200 200 202,.sub 199 199 200,.store 196 199,.add 194 194 153,.add 195 195 153,
  .add 196 196 150,.sub 197 197 150]

private def maskStep : Text := sequence [block [.load 20 194,copy 21 54],RightCoset.signCode,
  block [.store 194 23,.add 194 194 150,.sub 197 197 150]]

private def sumStep : Ops := [.load 199 194,.load 200 196,.mul 199 199 200,.add 201 201 199,
  .add 194 194 150,.add 196 196 150,.sub 198 198 150]

def writeCoordinate : Text := .seq (block [copy 20 201,copy 21 186]) (.seq Gamma.Arithmetic.normalize
  (block [.store 185 22,.add 185 185 150,.store 185 23,.add 185 185 150,
    .add 195 195 150,.sub 197 197 150]))

private def finishCoordinate : Text := sequence [
  block [.load 201 195,copy 196 48,copy 198 189],.whilePos 198 (block sumStep),writeCoordinate]

/-- Basis entries start after the original matrix, the prime, the n lifts, and the reduced
matrix header. 43--50 are the integer-preimage kernel's own layout registers. -/
def rightVector : Text := sequence [
  block [.const 4 1,.const 5 0,.const 6 2,copy 189 40,copy 7 40,.mul 50 40 40,
    .mul 187 50 153,.add 187 187 40,.const 188 4,.add 187 187 188,.add 187 187 0,
    .add 43 159 150,.add 44 43 50,.add 45 44 40,.add 46 45 50,.add 47 46 40,
    .add 48 47 50,.const 49 1],
  Candidate.IntegerPreimage.multiplyDenominators 187 50,
  Candidate.IntegerPreimage.multiplyDenominators 178 40,
  Candidate.IntegerPreimage.multiplyDenominators 160 40,
  block [copy 186 49],Candidate.IntegerPreimage.scaleArray 187 43 50,
  block [copy 194 178,copy 195 160,copy 196 44,copy 197 40],.whilePos 197 (block rhsStep),
  RightCore.code,block [copy 194 48,copy 197 40],.whilePos 197 maskStep,
  block [copy 194 43,copy 195 44,copy 185 179,copy 197 40],.whilePos 197 finishCoordinate]

end LinftySVP.Layered.Main.Impl.Build.Controller
