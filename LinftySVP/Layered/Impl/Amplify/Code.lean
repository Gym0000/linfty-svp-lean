import LinftySVP.Layered.Impl.Amplify.Stage
import LinftySVP.Layered.Impl.Merge.Addresses
import LinftySVP.Layered.Impl.Merge.InputSize

/-! C13 instruction text. The parent's live state is kept in the gap between
its input packet and the child page: the child pointer, the target
`X = (n+2)^n`, the current power `2^j` and the incumbent's words. The loop
runs while `2^j < X`, that is `clog₂ X = repetitions n` times. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit

abbrev chain := Merge.Machine.chain

/-- Constants, `n`, `S`, `3^n`, the child pointer `break+page` and `X`. -/
def startHead : Ops := Merge.Machine.constants ++ [.add 81 0 13,.load 40 81]
def startSave : Ops := [.add 90 40 14]
def startStore : Ops := [.load 92 1,.store 92 64,.add 93 92 13,.store 93 91,.add 93 93 13,
  .store 93 13,.add 17 93 13,.mul 18 40 14,.sub 16 92 18]
def startGuard : Ops := [.sub 4 91 13]

def roundsStart : Text := chain [block startHead, Merge.Machine.inputSizeCode,
  Merge.Machine.power 42 15 40, block [.const 58 0], Merge.Machine.addresses, block startSave,
  Merge.Machine.power 91 90 40, block startStore, Leaf.Copy.code, block startGuard]

/-- Stage the basic request: copy the parent packet to the child page. -/
def roundHead : Ops := [.const 12 0,.const 13 1,.load 92 0,.add 92 92 0,.add 92 92 13,
  .load 93 92,.sub 94 93 13,.store 94 0,.add 16 0 12,.add 17 93 12,.load 18 0,.add 18 18 13]
def roundTail : Ops := [.load 95 0,.add 95 95 93,.add 95 95 13,.store 1 95,.add 7 93 12,.const 8 0]
def prepRound : Text := chain [block roundHead, Leaf.Copy.code, block roundTail]

/-- Stage `[1] ++ B ++ incumbent ++ returned`, moving the returned words first. -/
def updHead : Ops := [.const 12 0,.const 13 1,.const 14 2,.const 15 3,
  .load 92 0,.add 92 92 0,.add 92 92 13,.load 93 92,.add 81 0 13,.load 40 81,
  .mul 41 40 40,.mul 41 41 14,.mul 42 40 14,.add 16 93 13,
  .add 17 16 14,.add 17 17 41,.add 17 17 42,.add 18 42 12]
def updBasis : Ops := [.add 16 0 13,.add 17 93 14,.add 18 41 13]
def updBest : Ops := [.add 16 92 15,.add 17 93 14,.add 17 17 41,.add 17 17 13,.add 18 42 12]
def updTail : Ops := [.add 94 41 14,.mul 95 42 14,.add 94 94 95,.store 93 94,.add 96 93 13,
  .store 96 13,.add 97 93 94,.add 97 97 13,.store 1 97,.add 7 93 12,.const 8 0]
def prepUpdate : Text := chain [block updHead, Leaf.Copy.code, block updBasis, Leaf.Copy.code,
  block updBest, Leaf.Copy.code, block updTail]

/-- Keep the returned incumbent, double the power and recompute the guard. -/
def nextHead : Ops := [.const 12 0,.const 13 1,.const 14 2,.const 15 3,
  .load 92 0,.add 92 92 0,.add 92 92 13,.load 93 92,.add 81 0 13,.load 40 81,
  .mul 18 40 14,.add 16 93 13,.add 17 92 15]
def nextTail : Ops := [.add 94 92 14,.load 95 94,.add 95 95 95,.store 94 95,
  .add 96 92 13,.load 97 96,.sub 4 97 95]
def roundNext : Text := chain [block nextHead, Leaf.Copy.code, block nextTail]

/-- Publish the incumbent as the parent's result packet. -/
def endHead : Ops := [.const 12 0,.const 13 1,.const 14 2,.const 15 3,
  .load 92 0,.add 92 92 0,.add 92 92 13,.add 81 0 13,.load 40 81,.mul 42 40 14,
  .add 18 42 12,.add 16 92 15,.add 17 0 13]
def endTail : Ops := [.store 0 42,.add 94 0 42,.add 94 94 13,.store 1 94]
def roundsEnd : Text := chain [block endHead, Leaf.Copy.code, block endTail]

structure Installed (s : Image) : Prop where
  start : s.part .roundsStart = roundsStart
  next : s.part .roundNext = roundNext
  finish : s.part .roundsEnd = roundsEnd
  prepRound : s.prepare .round = prepRound
  recvRound : s.receive .round = .skip
  prepUpdate : s.prepare .roundUpdate = prepUpdate
  recvUpdate : s.receive .roundUpdate = .skip

def body (s : Image) : Text := .seq (s.invoke .round s.basicText)
  (.seq (s.invoke .roundUpdate (s.part .candidate)) (s.part .roundNext))

theorem amplifiedText_eq (s : Image) :
    s.amplifiedText = .seq (s.part .roundsStart) (.seq (.whilePos 4 (body s)) (s.part .roundsEnd)) := rfl

end LinftySVP.Layered.Main.Impl.Amplify
