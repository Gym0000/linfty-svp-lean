import LinftySVP.Layered.Impl.Build.Start
import LinftySVP.Layered.Impl.Build.Moves

/-! Materialization of a leaf or fresh activation in its page. Registers 149--177
are caller temporaries. The six-word root directory and the live page survive a child
call. Only the sign of the remaining depth is used to select a new node's route. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit

namespace Controller
abbrev Reg := Fin 256
def sequence := Merge.Machine.chain
def copy (d s : Reg) : Named.Op Reg := .add d s 149
def cursor (base : Reg) (offset : ℕ) : Ops := [.const 170 offset,.add 170 base 170]

/-- 164 = live page, 154 = 2n. The three vector slots precede the wire cache. -/
def locations : Ops := [.const 160 32,.add 160 164 160,.add 178 160 154,.add 179 178 154,
  .add 161 179 154,.add 162 161 150,.add 163 162 156]

private def flags : Text := .ifPos 158
  (block [.const 167 0,.const 168 1,copy 165 161,.add 166 156 150])
  (block [.const 167 1,.const 168 0,copy 165 162,.add 166 156 154])

/-- The caller supplies the offset pointer in 172 and the remaining depth in 158. -/
def placeVectors : Text := .seq (block locations) (.seq (Moves.copyRegs 172 160 154)
  (.seq (Moves.copyRegs 171 162 156) (Moves.copyRegs 160 163 154)))

def markEntry : Text := .seq flags (.seq (block ([.store 161 150,.store 151 164] ++ cursor 164 8))
  (.seq (Moves.storeRegs [167,168,165,166,158,149]) (.atom (.const 4 1))))

def enterNode : Text := .seq placeVectors markEntry

private def rootRead : Ops := [.const 149 0,.const 150 1,.const 153 2,.load 151 1,
  .sub 152 64 151,.mul 154 40 153,.load 155 0,.sub 156 155 154,.add 157 0 156,
  .load 158 157]

private def rootSave : Ops := [.sub 156 156 150,.add 159 158 150,.mul 159 159 152,.add 159 151 159,
  copy 164 151,.add 171 0 150,.add 172 157 150,copy 177 27,copy 170 151]

def rootLayout : Text := .seq (block rootRead) (block rootSave)

/-- At an arbitrary return, reload the directory without using registers left by the child. -/
def reload : Ops := [.const 149 0,.const 150 1,.const 153 2,.load 155 0,.add 151 0 155,
  .add 151 151 150,.load 164 151,.add 173 151 150,.load 152 173,.add 173 173 150,
  .load 159 173,.add 173 173 150,.load 156 173,.add 173 173 150,.load 177 173,
  .add 173 173 150,.load 40 173,.mul 154 40 153,.add 171 0 150,
  .const 173 12,.add 173 164 173,.load 158 173] ++ locations

def startFront : Text := .seq measureFrame (.seq rootLayout
  (.seq (Moves.storeRegs [151,152,159,156,177,40]) (block [.sub 173 159 150,.store 173 0])))

def start : Text := .seq startFront enterNode
end Controller

def treeStart : Text := Controller.start

end LinftySVP.Layered.Main.Impl.Build
