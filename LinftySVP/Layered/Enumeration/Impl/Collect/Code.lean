import LinftySVP.Layered.Enumeration.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Candidate

/-! The collect component's fixed RAM texts. The parent packet is parked
below its coordinate child. Journal writes use the descriptor's log base. -/

namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open private Main.Impl.Candidate.startVector Main.Impl.Candidate.normScan
  Main.Impl.Candidate.IntegerPreimage.scratchLayout
  Main.Impl.Candidate.IntegerPreimage.clearFractions
  Main.Impl.Candidate.IntegerPreimage.makeGram
  Main.Impl.Candidate.IntegerPreimage.makeNormalRhs
  Main.Impl.Candidate.IntegerPreimage.buildAdj
  Main.Impl.Candidate.IntegerPreimage.divideTest from LinftySVP.Layered.Impl.Candidate

def publishPacket : Ops :=
  [.store 0 21, .add 22 0 21, .add 22 22 4, .store 1 22]

def coordinateInput : Ops :=
  [.const 4 1, .const 5 0, .const 6 2, .add 7 0 4, .load 7 7,
    .mul 39 7 7, .add 39 39 39, .add 39 39 6, .add 39 0 39]

def nonzeroStart : Ops := [.const 56 0, .add 57 7 5, .add 58 39 5]

def nonzeroItem : Ops :=
  [.load 59 58, .mul 59 59 59, .add 56 56 59, .add 58 58 6, .sub 57 57 4]

def nonzeroScan : Text :=
  .seq (block nonzeroStart) (.whilePos 57 (block nonzeroItem))

/-- The coordinate packet starts its matrix one word before the old update ABI. -/
def coordinateLayout : Ops :=
  Main.Impl.Candidate.IntegerPreimage.scratchLayout ++ [.sub 51 51 4]

def preimage : Text :=
  .seq (.seq (block coordinateLayout) Main.Impl.Candidate.IntegerPreimage.clearFractions)
    (.seq (.seq Main.Impl.Candidate.IntegerPreimage.makeGram
        Main.Impl.Candidate.IntegerPreimage.makeNormalRhs)
      (.seq Main.Impl.Candidate.IntegerPreimage.buildAdj
        Main.Impl.Candidate.IntegerPreimage.divideTest))

def quotientStart : Ops := [.add 60 48 5, .add 61 0 6, .add 62 7 5]

def quotientItem : Ops :=
  [.load 63 60, .ediv 63 63 54, .store 61 63, .add 60 60 4, .add 61 61 4, .sub 62 62 4]

def quotientFinish : Ops :=
  [.add 21 7 4, .add 23 0 4, .store 23 5] ++ publishPacket

def quotientReply : Text :=
  .seq (block quotientStart) (.seq (.whilePos 62 (block quotientItem)) (block quotientFinish))

def rejectOps : Ops := [.const 21 1, .add 23 0 4, .const 24 (-1), .store 23 24] ++ publishPacket

def coordinates : Text :=
  .seq (block coordinateInput) (.seq nonzeroScan
    (.ifPos 56 (.seq preimage (.ifPos 41 quotientReply (block rejectOps))) (block rejectOps)))

/-- Registers 110 and 111 hold the end of the payload and the descriptor base,
112 and 114 hold n and 2n, 113 holds logBase, and 115 and 116 address B and x.
The seed uses its initial vector in the same suffix position as an update. -/
def parentLayout : Ops :=
  [.const 4 1, .const 5 0, .const 6 2, .const 141 6, .const 142 4,
    .load 110 0, .add 110 0 110, .add 110 110 4,
    .sub 111 110 141, .load 112 111, .add 113 111 6, .add 113 113 4, .load 113 113,
    .add 114 112 112, .add 115 0 6, .add 115 115 4, .sub 116 111 114, .add 7 112 5]

/-- Initialize the existing absolute-magnitude scan and canonicalize the
selected numerator. The positive denominator already represents lowest terms. -/
def normFrom (source : Fin 256) : Text :=
  .seq (block (Main.Impl.Candidate.startVector source))
    (.seq Main.Impl.Candidate.normScan
      (.seq (.atom (.sub 25 5 23)) (.ifPos 25 (.atom (.add 23 25 5)) .skip)))

def copyFrom (source dest count : Fin 256) : Text :=
  .seq (block [.add 16 source 5, .add 17 dest 5, .add 18 count 5]) Main.Impl.Leaf.Copy.code

def columnItem : Ops :=
  [.load 135 132, .load 136 133, .sub 135 135 136, .mul 135 135 135, .add 130 130 135,
    .add 135 132 4, .load 135 135, .add 136 133 4, .load 136 136,
    .sub 135 135 136, .mul 135 135 135, .add 130 130 135,
    .add 132 132 114, .add 133 133 6, .sub 131 131 4]

def columnStart : Ops := [.const 130 0, .add 131 112 5, .add 132 126 5, .add 133 116 5]

def compareColumn : Text :=
  .seq (block columnStart) (.seq (.whilePos 131 (block columnItem))
    (.seq (.ifPos 130 .skip (.atom (.add 128 127 5)))
      (block [.add 126 126 6, .add 127 127 4, .sub 129 129 4])))

def findColumnStart : Ops := [.add 126 115 5, .const 127 0, .const 128 0, .add 129 112 5]

def findSeedColumn : Text :=
  .seq (block findColumnStart) (.whilePos 129 compareColumn)

def seedHeader : Ops :=
  [.store 113 5, .add 120 113 4, .store 120 4,
    .add 123 120 4, .store 123 23, .add 123 123 4, .store 123 24, .add 119 113 142]

def seedKeyStart : Ops := [.add 132 119 114, .const 127 0, .add 129 112 5]

def seedKeyItem : Text :=
  .seq (block [.sub 135 127 128, .mul 135 135 135])
    (.seq (.ifPos 135 (.atom (.store 132 5)) (.atom (.store 132 4)))
      (block [.add 132 132 4, .add 127 127 4, .sub 129 129 4]))

def seedSet : Text :=
  .seq (block parentLayout) (.seq findSeedColumn (.seq (normFrom 116)
    (.seq (block seedHeader) (.seq (copyFrom 116 119 114)
      (.seq (block seedKeyStart) (.seq (.whilePos 129 seedKeyItem) (Amplify.returnHandle 6)))))))

/-- Stage the child immediately after the backlink at the parent break. The
basis and the proposed vector are copied into a disjoint packet. -/
def prepareLayout : Ops :=
  [.add 7 110 4, .const 8 0, .store 110 0,
    .add 143 0 6, .sub 117 116 114, .sub 144 117 143, .add 145 7 4,
    .add 146 145 144, .add 147 144 114]

def prepareHead : Ops := [.store 7 147, .add 148 7 147, .add 148 148 4, .store 1 148]

def prepareCoordinates : Text :=
  .seq (block parentLayout) (.seq (block prepareLayout) (.seq (copyFrom 143 145 144)
    (.seq (copyFrom 116 146 114) (block prepareHead))))

/-- The restored parent header locates the child. Reload its actual tag and
retain the address of the first coordinate for the journal append. -/
def receiveOps : Ops :=
  [.const 4 1, .load 110 0, .add 110 0 110, .add 110 110 4, .store 1 110,
    .add 118 110 4, .add 118 118 4, .load 3 118, .add 3 3 4, .add 118 118 4]

def receiveCoordinates : Text := block receiveOps

def updateSetup : Ops := [.sub 117 116 114, .add 125 117 5]

def readRadius : Ops :=
  [.add 121 23 5, .add 122 24 5, .add 120 113 4, .load 120 120,
    .add 123 113 6, .load 123 123, .add 124 113 6, .add 124 124 4, .load 124 124,
    .mul 137 121 124, .mul 138 123 122, .sub 137 137 138]

def rowAddress : Ops :=
  [.add 119 114 112, .mul 119 120 119, .add 119 119 142, .add 119 113 119]

def finishAppend : Ops := [.add 123 113 4, .add 124 120 4, .store 123 124, .sub 138 5 137]

def startEpoch : Ops :=
  [.store 113 120, .add 123 113 6, .store 123 121, .add 123 123 4, .store 123 122]

def appendRecord : Text :=
  .seq (block rowAddress) (.seq (copyFrom 116 119 114)
    (.seq (block [.add 149 119 114]) (.seq (copyFrom 118 149 112)
      (.seq (block finishAppend) (.ifPos 138 (block startEpoch) .skip)))))

def compareIncumbent : Ops := [.mul 137 23 122, .mul 138 121 24, .sub 137 137 138]

def acceptCandidate : Text :=
  .seq (normFrom 116) (.seq (block readRadius)
    (.seq (.ifPos 137 .skip appendRecord)
      (.seq (normFrom 117) (.seq (block compareIncumbent)
        (.ifPos 137 (.atom (.add 125 116 5)) .skip)))))

def publishBest : Text :=
  .seq (block [.add 150 0 4, .add 151 150 114]) (.seq (copyFrom 125 150 114)
    (.seq (copyFrom 111 151 141) (block ([.add 21 114 141] ++ publishPacket))))

def acceptSet : Text :=
  .seq (block parentLayout) (.seq (block updateSetup)
    (.seq (.ifPos 3 acceptCandidate .skip) publishBest))

def keepSet : Text := Amplify.returnHandle 6

def collectCode : CollectCode :=
  ⟨coordinates, seedSet, acceptSet, keepSet, prepareCoordinates, receiveCoordinates⟩

/-- One legacy integer-preimage budget and room for the linear scan and division. -/
def needCheck : Need := fun _ => ⟨10^51, 64⟩

/-- Quadratic seed-column comparison and packet copies, with room for both
adapters, the journal transaction and the mode test. -/
def needCandidate : Need := fun _ => ⟨10000, 2⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
