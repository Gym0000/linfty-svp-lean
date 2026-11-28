import LinftySVP.Layered.Impl.Build.RightWire
import LinftySVP.Layered.Impl.Build.Frame

/-! Caller-owned receives in the fixed DFS text. Left returns install the saved right
offset in the same child page. Right returns pop one page and concatenate the two
ordered occurrence packets for the merge. All stops return the exact child packet. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit

namespace Controller
def inspectAddress : Ops := [.const 146 1,.load 140 0,.add 140 0 140,.add 140 140 146,
  .load 141 140,.sub 142 141 140,.const 143 2,.add 143 140 143,.load 143 143,.add 143 143 146]
def inspectResult : Text := .seq (block inspectAddress)
  (block [.load 144 143,.const 145 0,.sub 144 145 144])

private def push : Text := sequence [
  block [.add 172 159 153],Moves.copyRegs 172 178 154,rightVector,
  block [copy 172 178,.add 164 164 152,.sub 158 158 150],enterNode]

/-- At the child return, 175 is the length of its list packet (including occurrence count).
Keep the current page and level in 180 and 181 while locating the parent. -/
private def parentLayout : Ops := [copy 180 164,copy 181 158,.sub 164 164 152] ++ locations ++
  [.const 173 13,.add 173 164 173,.load 169 173,.add 182 163 150,.load 175 159,
   .sub 175 175 150,.add 172 159 153]

private def startRight : Text := sequence [Moves.copyRegs 172 182 175,
  block [.const 173 13,.add 173 164 173,.store 173 150,copy 172 179,copy 164 180,copy 158 181],enterNode]

private def startMerge : Text := sequence [
  block [.load 183 182,.mul 183 183 154,.add 183 183 150,.add 184 182 183],
  Moves.copyRegs 172 184 175,
  block [.add 158 181 150,.sub 173 177 158,.store 163 173,
    .add 166 156 150,.add 166 166 183,.add 166 166 175,.store 151 164] ,
  block (cursor 164 8), Moves.storeRegs [149,149,162,166,158],.atom (.const 4 1)]

def offsetReturn : Text := .seq inspectResult (.ifPos 144 publishPacket (.seq (block reload) push))
def finishNested : Text := .seq (block reload) (.seq (block parentLayout) (.ifPos 169 startMerge startRight))
def listReturn : Text := .seq inspectResult (.ifPos 144 publishPacket (.ifPos 142 finishNested publishPacket))
end Controller

def offsetReceive := Controller.offsetReturn
def leafReceive := Controller.listReturn
def mergeReceive := Controller.listReturn

def code : Code where
  start := treeStart
  action := treeAction
  prepLeaf := leafPrepare
  prepOffset := offsetPrepare
  prepMerge := mergePrepare
  recvLeaf := leafReceive
  recvOffset := offsetReceive
  recvMerge := mergeReceive

end LinftySVP.Layered.Main.Impl.Build
