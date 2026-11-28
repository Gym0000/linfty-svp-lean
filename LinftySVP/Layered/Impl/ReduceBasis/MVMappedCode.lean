import LinftySVP.Layered.Impl.ReduceBasis.MVBasicPreparation
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedModel
import LinftySVP.Layered.Impl.ReduceBasis.MVPreparedReturn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open FasterSVP.GDD26 (intMatrixRat)

def answerBase (fp : ℕ) := fp+2
def preparedBase (fp d : ℕ) := answerBase fp+3*d

/-- Registers 249 and 250 keep the preparation history throughout the map.
251 holds its sum of child work. 253 and 254 retain its local fee and peak.
255 points to two words containing the original width and change pointer. -/
def saveOps : Ops := [
  .const 150 0,.add 255 168 150,.store 255 215,.const 151 1,.add 151 255 151,.store 151 194,
  .add 253 216 150,.add 254 217 150,.sub 251 218 216,
  .const 151 3,.mul 151 151 161,.add 151 151 255,.const 150 2,.add 168 151 150]

def rankOps : Ops := [.add 162 161 161,.const 165 0,.const 166 0,.const 167 0,.mul 168 160 162,.add 168 164 168]
def joinCost : Text := .seq (block [.add 216 216 253,.sub 154 254 217])
  (.ifPos 154 (op (.add 217 254 44)) .skip)

def changeOps : Ops := [.load 252 255,.add 252 252 152,.const 151 1,.add 151 255 151,.load 164 151,
  .add 160 161 44,.add 162 161 161]

def measure : Text := seqs [block changeOps,basisWidth,op (.add 252 252 152),coeffWidth 146 139,
  op (.add MV.widthArg 252 139),charge]

/-- The two output slices are separated by d words. Either possible borrowed
pointer, including zero, leaves one of them available for the full product. -/
def destOps : Ops := [.const 150 2,.add 166 255 150,.add 151 166 161,.sub 151 151 146]
def moveDest : Ops := [.add 166 166 161,.add 166 166 161]
def headOps : Ops := [.add 163 161 44,.add 165 146 44]
def publishOps : Ops := [.add 146 166 44,.add 218 216 251]
def transport : Text := seqs [block destOps,.ifPos 151 (block moveDest) .skip,
  block headOps,SlideHead.code,block publishOps]

def tail : Text := seqs [block saveOps,BasisCopy.code,block rankOps,Pick.prepared,joinCost,measure,transport]
def basicOps : Ops := [.const 150 8,.mul 168 150 161,.add 168 183 168,.const 150 0,
  .add 218 216 150,.const 249 0,.const 250 0]
def basicCode : Text := .seq BasicPreparation.code (.seq (block basicOps) tail)
def frame (p m d : ℕ) := LLL.limit (BasicPreparation.scratch p m d) m d
def basicArea (p m d : ℕ) : MVTrace.Area :=
  ⟨BasicPreparation.scratch p m d,Rank.limit (preparedBase (frame p m d) d) m d⟩

theorem basic_heap {p m d} : p+2*m*d ≤ (basicArea p m d).lo := by
  simp [basicArea,BasicPreparation.scratch,Nat.mul_assoc]

theorem change_width {d} (U : Change d) : width (SlideWire.changeGrid U)=width (intMatrixRat U) := by
  unfold C5.width
  rw [Preprocessing.Encoding.size_eq_sum,Preprocessing.Encoding.size_eq_sum]
  have h := Finset.sum_comm (f := fun i j : Fin d => (FasterSVP.GDD26.encRat (U j i : ℚ)).length)
    (s := Finset.univ) (t := Finset.univ)
  simp only [SlideWire.changeGrid,intMatrixRat] at *
  rw [h]
  rfl

theorem destination {fp sp d : ℕ} :
    let a := answerBase fp
    let dst := if sp<a+d then a+d+d else a
    a ≤ dst ∧ dst+d ≤ preparedBase fp d ∧ (dst+d ≤ sp ∨ sp+d ≤ dst) := by
  dsimp only
  unfold preparedBase
  split <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
