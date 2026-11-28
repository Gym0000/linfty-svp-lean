import LinftySVP.Layered.Impl.Kit
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-! Parameter preparation from the original C3 packet. The determinant uses
Bird's division-free recurrence on three row-major integer matrices. -/

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit
namespace Prepare

abbrev Reg := Fin 256
def sequence (xs : List Text) : Text := xs.foldr Named.Stmt.seq .skip
def move (dst src : Reg) : Text := .atom (.add dst src 5)

/-- Register 5 is zero. The argument of the width scan may be signed. -/
def sizeOf (src dst : Reg) : Text := sequence [
  move 38 src, .ifPos 38 .skip (.atom (.sub 38 5 38)), .atom (.const dst 0),
  .whilePos 38 (block [.add dst dst 3, .ediv 38 38 4])]

def clogOf (src dst : Reg) : Text := .seq (.atom (.sub 39 src 3)) (sizeOf 39 dst)

/-- Raise the value in register 40 to the exponent in 41. -/
def power : Text := sequence [.atom (.const 42 1),
  .whilePos 41 (sequence [.atom (.emod 43 41 4), .ifPos 43 (.atom (.mul 42 42 40)) .skip,
    block [.mul 40 40 40, .ediv 41 41 4]])]

private def powLit (base : Reg) (e : ℕ) (dst : Reg) : Text :=
  sequence [move 40 base, .atom (.const 41 e), power, move dst 42]
private def powReg (base e dst : Reg) : Text :=
  sequence [move 40 base, move 41 e, power, move dst 42]
private def litPow (base : ℕ) (e dst : Reg) : Text :=
  sequence [.atom (.const 40 base), move 41 e, power, move dst 42]

/-- Scan the canonical pairs. The two tagged dimension headers contribute
4 size(n)+2 bits. Each pair contributes 2 size(num)+2 size(den)+3 bits. -/
def readPacket : Text := sequence [
  block [.const 3 1,.const 4 2,.const 5 0,.add 65 0 3,.load 6 65,.mul 64 6 6,
    .add 65 65 3,.add 69 64 5,.const 66 1], sizeOf 6 7,
  block [.const 70 4,.mul 7 7 70,.add 7 7 4],
  .whilePos 69 (sequence [
    .atom (.load 70 65), sizeOf 70 71, block [.add 65 65 3,.load 70 65,.mul 66 66 70],
    sizeOf 70 72, block [.add 71 71 72,.mul 71 71 4,.add 7 7 71,.const 72 3,
      .add 7 7 72,.add 65 65 3,.sub 69 69 3]]),
  block [.load 67 65,.add 65 65 3,.load 68 65]]

/-- A, F and the next F occupy adjacent n²-word slices above the old break. -/
def integerMatrix : Text := sequence [
  block [.load 60 1,.add 61 60 64,.add 62 61 64,.add 69 62 64,.store 1 69,
    .add 69 64 5,.add 70 60 5,.add 71 61 5,.add 65 0 4],
  .whilePos 69 (block [.load 72 65,.add 65 65 3,.load 73 65,.add 65 65 3,
    .ediv 73 66 73,.mul 72 72 73,.store 70 72,.store 71 72,.add 70 70 3,
    .add 71 71 3,.sub 69 69 3])]

/-- Sum k>i of F[i,k]*A[k,j] and subtract A[i,j] times the tail diagonal.
Register 70 is i, 71 is j, and 72 is k. -/
private def birdEntry : Text := sequence [
  block [.const 76 0,.const 77 0,.add 72 70 3,.sub 75 6 72],
  .whilePos 75 (block [
    .mul 78 72 6,.add 79 78 72,.add 79 61 79,.load 79 79,.add 76 76 79,
    .add 78 78 71,.add 78 60 78,.load 78 78,.mul 79 70 6,.add 79 79 72,
    .add 79 61 79,.load 79 79,.mul 79 79 78,.add 77 77 79,.add 72 72 3,.sub 75 75 3]),
  block [.mul 78 70 6,.add 78 78 71,.add 79 60 78,.load 79 79,.mul 76 76 79,
    .sub 77 77 76,.add 78 62 78,.store 78 77,.add 71 71 3,.sub 74 74 3]]

def determinant : Text := sequence [
  .atom (.sub 69 6 3),
  .whilePos 69 (sequence [block [.const 70 0,.add 73 6 5],
    .whilePos 73 (sequence [block [.const 71 0,.add 74 6 5],.whilePos 74 birdEntry,
      block [.add 70 70 3,.sub 73 73 3]]),
    block [.add 78 61 5,.add 61 62 5,.add 62 78 5,.sub 69 69 3]]),
  .atom (.load 63 61),.ifPos 63 .skip (.atom (.sub 63 5 63))]

/-- Test 16*n^8*(n+1)*19^j ≤ (n^3+1)*20^j using integers.
Register 80 retains Q for the shared rejection allowance. -/
def precision : Text := sequence [
  powLit 6 8 81, block [.const 83 16,.mul 81 81 83,.add 83 6 3,.mul 81 81 83],
  powLit 6 3 82, block [.add 82 82 3,.const 80 4,.const 83 19,.const 84 20,.sub 85 81 82],
  .whilePos 85 (block [.mul 81 81 83,.mul 82 82 84,.mul 80 80 4,.sub 85 81 82]),
  .atom (.add 81 6 4), powLit 81 10 81, .atom (.mul 81 81 80), clogOf 81 8]

/-- Sign-independent ceil of the target on positive scale packets.
Register 63 holds the absolute integer determinant and 66 the denominator. -/
def endpoint : Text := sequence [
  block [.const 81 9,.mul 81 81 68],powReg 81 6 81,
  block [.mul 81 81 63,.const 82 4,.mul 82 82 8],litPow 2 82 82,
  block [.mul 81 81 82,.const 82 8,.mul 82 82 67,.mul 82 82 66],powReg 82 6 82,
  block [.add 81 81 82,.sub 81 81 3,.ediv 10 81 82,.sub 81 4 10],
  .ifPos 81 (move 10 4) .skip]

/-- Find the least integer k with 9^n ≤ 2^n*k² by binary search. -/
def intensity : Text := sequence [
  litPow 9 6 81,litPow 2 6 82,litPow 3 6 83,
  block [.const 84 0,.add 85 83 5,.sub 86 85 3],
  .whilePos 86 (sequence [block [.add 87 84 85,.ediv 87 87 4,.mul 88 87 87,
    .mul 88 88 82,.sub 88 81 88], .ifPos 88 (move 84 87) (move 85 87),
    block [.sub 86 85 84,.sub 86 86 3]]),
  block [.const 81 3,.mul 81 81 8],litPow 2 81 81,.atom (.mul 85 85 81)]

/-- Register 32 retains the attempt cap. Registers 11 and 12 are T and R. -/
def budgets : Text := sequence [
  .atom (.add 81 7 3),powLit 81 7 81,
  block [.const 82 10000,.mul 81 81 82,.add 82 80 3,.mul 81 81 82,
    .add 82 6 7,.add 82 82 3],powLit 82 128 82,
  block [.const 84 (10^60),.mul 82 82 84,.mul 82 82 83,.const 84 8,.mul 84 84 8],
  litPow 2 84 84,
  block [.mul 82 82 84,.const 84 3,.mul 84 84 85,.add 86 6 3,.mul 84 84 86,
    .add 82 82 84,.add 82 82 86,.mul 81 81 82],clogOf 81 32,
  block [.add 32 32 6,.const 81 20,.add 32 32 81,.mul 81 10 4],sizeOf 81 12,
  block [.add 12 12 3,.const 81 12,.add 11 6 8,.add 11 11 81,.mul 11 11 12,.mul 11 11 11],
  sizeOf 11 12,block [.add 12 12 6,.add 12 12 81]]

def code : Text := sequence [readPacket,integerMatrix,determinant,precision,endpoint,intensity,budgets]

end Prepare
end LinftySVP.Layered.Main.Impl.Prime
