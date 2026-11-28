import LinftySVP.Layered.Impl.Terminal.Workspace
import LinftySVP.Layered.Impl.Terminal.Directory
import LinftySVP.Layered.Impl.Prime.Prepare

/-! Construction of the labelled directory from the original terminal packet.
Integer cofactors of the pivot row are shared by every occurrence. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Machine
open Algorithm Structured Kit

private def equal (x y : Reg) (yes no : Text) : Text :=
  .seq (block [.sub 239 x y,.mul 239 239 239]) (.ifPos 239 no yes)

private def clearDen : Text := seqs [
  block (loadSlot 185 Slot.dim ++ [.mul 186 185 185,.const 182 1,.add 187 0 three]),
  counted 186 (block [.load 188 187,.mul 182 182 188,.add 187 187 two])]

/-- Selector 180 is zero for the original integer matrix and i+1 for its
pivot column replaced by the unit vector e_i. Register 184 receives the
signed Bird entry. The parity sign is the same in every determinant. -/
private def detEntry : Text :=
  let ordinary := block [.load 148 143,.add 149 143 one,.load 149 149,.ediv 149 182 149,.mul 148 148 149]
  let unitEntry := .seq (.atom (.add 149 140 one)) (equal 149 180 (set 148 1) (set 148 0))
  let choose := .ifPos 180 (equal 141 181 unitEntry ordinary) ordinary
  .seq choose (block [.store 144 148,.store 145 148,.add 144 144 one,.add 145 145 one,
    .add 143 143 two,.add 141 141 one])

private def determinant : Text := seqs [
  block (loadSlot 60 Slot.matrices ++ loadSlot 6 Slot.dim ++
    [.mul 146 6 6,.add 61 60 146,.add 62 61 146,mov 144 60,mov 145 61,
     .add 143 0 two,.const 140 0,mov 147 6,.const 3 1,.const 5 0]),
  counted 147 (seqs [block [.const 141 0,mov 142 6],counted 142 detEntry,.atom (.add 140 140 one)]),
  Prime.Prepare.determinant,.atom (.load 184 61)]

def prepareLabels : Text := seqs [
  block (loadSlot 6 Slot.modulus ++ loadSlot 15 Slot.digits ++ [.const 9 1,.const 10 0]),
  Gamma.Pivot.code,block (saveSlot Slot.pivot 17 ++ saveSlot Slot.bezout 34 ++ [mov 181 17]),
  clearDen,set 180 0,determinant,block (saveSlot Slot.denominator 63 ++ [.sub 183 zero 184]),
  .ifPos 183 (.atom (.sub 183 zero 182)) (.atom (mov 183 182)),block (saveSlot Slot.numeratorScale 183 ++
    loadSlot 189 Slot.coefficients ++ loadSlot 190 Slot.dim ++ [.const 180 1]),
  counted 190 (.seq determinant (block [.store 189 184,.add 189 189 one,.add 180 180 one]))]

/-- One coordinate of the half-open mask and of the common-denominator
dot product with the signed cofactor row. -/
private def coordinate : Text := seqs [
  block [.load 115 110,.add 116 110 one,.load 116 116,.load 117 111,.add 118 111 one,.load 118 118,
    .load 119 112,.mul 120 115 118,.mul 121 117 116,.sub 120 120 121,.mul 121 116 118,
    .mul 120 120 119,.mul 120 120 114,.mul 113 113 121,.add 113 113 120,.mul 114 114 121,
    .mul 122 115 126,.mul 122 122 two,.mul 123 125 116,.sub 124 zero 123,.sub 124 124 122,
    .mul 127 127 two],
  .ifPos 124 (.atom (.add 127 127 one))
    (.seq (.atom (.sub 124 123 122)) (.ifPos 124 .skip (.atom (.add 127 127 one)))),
  block [.add 110 110 two,.add 111 111 two,.add 112 112 one]]

private def occurrence : Text := seqs [
  equal 130 132 (.atom (mov 131 133)) .skip,
  block (loadSlot 111 Slot.center ++ loadSlot 112 Slot.coefficients ++ loadSlot 128 Slot.dim ++
    [mov 110 131,.const 113 0,.const 114 1,.const 127 0]),
  counted 128 coordinate,
  block [.mul 113 113 134,.mul 113 113 135,.mul 114 114 136,.ediv 113 113 114,
    .mul 113 113 137,.emod 113 113 134,.store 138 113,.add 138 138 one,.store 138 130,
    .add 138 138 one,.store 139 127,.add 139 139 one,.add 131 131 129,.add 130 130 one]]

def labelRecords : Text := seqs [
  block (loadSlot 110 Slot.ell ++ [.load 125 110,.add 110 110 one,.load 126 110] ++
    loadSlot 129 Slot.stride ++ loadSlot 131 Slot.leftRows ++ loadSlot 132 Slot.leftCount ++
    loadSlot 133 Slot.rightRows ++ loadSlot 134 Slot.modulus ++ loadSlot 135 Slot.numeratorScale ++
    loadSlot 136 Slot.denominator ++ loadSlot 137 Slot.bezout ++ loadSlot 138 Slot.records ++
    loadSlot 139 Slot.masks ++ loadSlot 140 Slot.total ++ [.const 130 0]),
  counted 140 occurrence]

private def sortPass : Text := seqs [
  block [mov 152 148,mov 153 150,.const 154 0],
  counted 153 (seqs [block [.load 155 152,.ediv 156 155 151,.emod 156 156 two,.add 152 152 two],
    .ifPos 156 .skip (.atom (.add 154 154 one))]),
  block [mov 152 148,mov 153 150,mov 157 149,.mul 158 154 two,.add 158 149 158],
  counted 153 (seqs [block [.load 155 152,.add 152 152 one,.load 159 152,.add 152 152 one,
    .ediv 156 155 151,.emod 156 156 two],
    .ifPos 156 (block [.store 158 155,.add 158 158 one,.store 158 159,.add 158 158 one])
      (block [.store 157 155,.add 157 157 one,.store 157 159,.add 157 157 one])]),
  block [mov 152 148,mov 148 149,mov 149 152,.mul 151 151 two,.sub 153 160 151]]

/-- Stable LSD passes move complete key/combined-ID records. The class mask
is addressed by that combined ID and never moves. -/
def sortRecords : Text := seqs [
  block (loadSlot 148 Slot.records ++ loadSlot 149 Slot.radixTemp ++ loadSlot 150 Slot.total ++
    loadSlot 160 Slot.modulus ++ [.add 160 160 one,.const 151 1,.sub 153 160 151]),
  .whilePos 153 sortPass,block (saveSlot Slot.records 148 ++ saveSlot Slot.radixTemp 149)]

def makeDirectory : Text := seqs [prepareLabels,labelRecords,sortRecords]

end LinftySVP.Layered.Main.Impl.Terminal.Machine
