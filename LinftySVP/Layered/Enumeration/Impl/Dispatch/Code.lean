import LinftySVP.Layered.Enumeration.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Merge.Powers
import LinftySVP.Layered.Impl.Merge.InputSize

namespace LinftySVP.Layered.Enumeration.Impl.Dispatch
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Merge

/-- The input-size scan takes the basis at packet offset 2 and the dimension
in register 40. It leaves the original packet and register 2 in place. -/
def seedHead : Ops :=
  Machine.constants ++ [.add 81 0 13, .load 40 81]

def setupPowers (L : Layout) : Ops :=
  [.add 46 40 80, .add 46 46 13,
    .const 47 L.coordinate.degree, .const 48 (L.coordinate.coefficient+1 : ℕ),
    .const 50 L.slotPoly.degree, .const 51 (L.slotPoly.coefficient+1 : ℕ)]

/-- Registers 49, 52, 53 initially hold the three powers. Finally
49 = H, 52 = slots, 55 = logBase and 57 = vectors. -/
def layoutValues : Ops :=
  [.mul 49 49 48,
    .mul 52 52 51, .mul 52 52 53, .add 52 52 14,
    .add 54 52 13, .add 55 40 14, .mul 56 49 14, .const 57 64, .add 56 56 57,
    .mul 55 55 56, .const 58 16, .mul 55 55 58, .mul 55 54 55, .add 55 2 55,
    .mul 54 40 15, .mul 54 52 54, .add 54 55 54, .const 58 4, .add 54 54 58,
    .mul 56 52 14, .add 54 54 57, .add 54 54 56,
    .add 57 54 57, .add 57 57 56, .const 58 12, .add 57 57 58]

def saveHandle : Ops :=
  Amplify.parentEnd ++
    [.store 22 40, .add 23 22 13, .store 23 80, .add 23 23 13, .store 23 49,
      .add 23 23 13, .store 23 55, .add 23 23 13, .store 23 52,
      .add 23 23 13, .store 23 57]

/-- All three children start just after six spilled descriptor words and
the backlink. The parent header remains in place. -/
def stageChild : Ops :=
  [.const 25 6, .add 23 22 25, .store 23 0, .add 7 23 13, .const 8 0]

def stageSeed : Ops :=
  stageChild ++
    [.add 16 0 13, .add 17 7 13, .store 17 8, .add 17 17 13,
      .add 18 21 25, .add 21 18 13]

def prepareSeed (L : Layout) : Text :=
  .seq (block seedHead) (.seq Machine.inputSizeCode
    (.seq (block (setupPowers L)) (.seq (Machine.power 49 46 47)
      (.seq (Machine.power 52 46 50) (.seq (Machine.power 53 15 40)
        (.seq (block (layoutValues ++ saveHandle ++ stageSeed))
          (.seq Main.Impl.Leaf.Copy.code (block Amplify.childHeader))))))))

def receiveSeed : Text := block (Amplify.parentEnd ++ [.store 1 22])

def prepareLargeHead : Ops :=
  Amplify.parentEnd ++ stageChild ++
    [.add 16 0 13, .add 17 7 13, .add 21 21 25, .add 18 21 8]

def prepareLarge : Text :=
  .seq (block prepareLargeHead) (.seq Main.Impl.Leaf.Copy.code (block Amplify.childHeader))

def prepareSmallHead : Ops :=
  Amplify.parentEnd ++ stageChild ++ [.add 16 0 13, .add 17 7 13, .const 18 3]

def prepareSmallHandle : Ops :=
  [.add 16 22 8, .const 26 4, .add 17 7 26, .const 18 6, .const 21 9]

def prepareSmall : Text :=
  .seq (block prepareSmallHead) (.seq Main.Impl.Leaf.Copy.code
    (.seq (block prepareSmallHandle) (.seq Main.Impl.Leaf.Copy.code
      (block Amplify.childHeader))))

def dispatchCode (L : Layout) : DispatchCode where
  prepareSeed := prepareSeed L
  receiveSeed := receiveSeed
  prepareSmall := prepareSmall
  receiveSmall := Amplify.returnHandle 0
  prepareLarge := prepareLarge
  receiveLarge := Amplify.returnHandle 0

end LinftySVP.Layered.Enumeration.Impl.Dispatch
