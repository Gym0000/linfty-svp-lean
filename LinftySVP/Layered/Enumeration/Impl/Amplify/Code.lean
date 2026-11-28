import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Impl.Leaf.Copy

namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

/-- Find the first word after the parent packet. -/
def parentEnd : Ops :=
  [.const 13 1, .load 21 0, .add 22 0 21, .add 22 22 13]

/-- Reserve one word for the loop counter and one for the backlink. -/
def stageChild : Ops :=
  [.add 23 22 13, .store 23 0, .add 7 23 13, .const 8 0]

/-- The child payload length is in register 21. -/
def childHeader : Ops :=
  [.store 7 21, .add 24 7 21, .add 24 24 13, .store 1 24]

def prepareRoundHead : Ops :=
  parentEnd ++ [.store 22 4] ++ stageChild ++
    [.add 16 0 13, .add 17 7 13, .add 18 21 8]

def prepareRound : Text :=
  .seq (block prepareRoundHead) (.seq Main.Impl.Leaf.Copy.code (block childHeader))

def prepareUpdateHead : Ops :=
  parentEnd ++ stageChild ++
    [.const 25 6, .sub 16 22 25, .add 17 7 13, .const 26 2, .store 17 26,
      .add 17 17 13, .const 18 6, .const 21 7]

def prepareUpdate : Text :=
  .seq (block prepareUpdateHead) (.seq Main.Impl.Leaf.Copy.code (block childHeader))

/-- The backlink has restored register 0. Reload the counter from the spill
word and restore the parent's break. -/
def receiveUpdate : Ops := parentEnd ++ [.load 4 22, .store 1 22]

def finishHead (rewind : ℤ) : Ops :=
  parentEnd ++ [.const 25 rewind, .sub 16 22 25, .add 17 0 13, .const 18 6]

def finishTail : Ops :=
  [.const 21 6, .store 0 21, .add 24 0 21, .add 24 24 13, .store 1 24]

/-- With rewind 6 the descriptor is the packet suffix. With rewind 0 it
is in the first six spill cells. Forward copy also works on overlap. -/
def returnHandle (rewind : ℤ) : Text :=
  .seq (block (finishHead rewind)) (.seq Main.Impl.Leaf.Copy.code (block finishTail))

def amplifyCode : AmplifyCode where
  start := .skip
  next := block [.const 13 1, .sub 4 4 13]
  finish := returnHandle 6
  prepareRound := prepareRound
  receiveRound := .skip
  prepareUpdate := prepareUpdate
  receiveUpdate := block receiveUpdate

end LinftySVP.Layered.Enumeration.Impl.Amplify
