import LinftySVP.Layered.Impl.Amplify.Code

/-! The fixed text at the two solver sites. The caller parks the child pointer
at its old break and the backlink immediately below the child packet. -/

namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Kit

/-- Compute the page from the original basis and advance from the old break. -/
def address : Text := .seq (block Amplify.startHead) (.seq Merge.Machine.inputSizeCode
  (.seq (Merge.Machine.power 42 15 40) (.seq (block [.const 58 0]) Merge.Machine.addresses)))

/-- Register 42 holds the new payload length. Set the backlink and copy cursors. -/
def prepareHead : Ops :=
  [.load 92 1, .store 92 64, .sub 94 64 13, .store 94 0,
    .add 16 0 13, .add 17 64 13, .add 18 42 12]

def prepareTail : Ops :=
  [.store 64 42, .add 94 64 42, .add 94 94 13, .store 1 94, .add 7 64 12, .const 8 0]

def prepareWith (length : Named.Op (Fin 256)) : Text :=
  .seq address (.seq (block (length :: prepareHead)) (.seq Leaf.Copy.code (block prepareTail)))

/-- With cutoff two, the small branch is rank one and its basis payload has three words. -/
def prepareSmallSolver : Text := prepareWith (.const 42 3)

/-- The amplifier receives the entire seeded payload. -/
def prepareLargeSolver : Text := prepareWith (.load 42 0)

def receiveHead : Ops :=
  [.const 12 0, .const 13 1, .const 14 2, .load 92 0, .add 92 92 0, .add 92 92 13,
    .load 93 92, .add 81 0 13, .load 40 81, .mul 42 40 14,
    .add 18 42 12, .add 16 93 13, .add 17 0 13]

/-- Read the parent's dimension before overwriting its first payload word. -/
def receiveSmallSolver : Text :=
  .seq (block receiveHead) (.seq Leaf.Copy.code (block Amplify.endTail))

def receiveLargeSolver : Text := receiveSmallSolver

structure Code where
  prepareSmallSolver : Text
  receiveSmallSolver : Text
  prepareLargeSolver : Text
  receiveLargeSolver : Text

def code : Code := ⟨prepareSmallSolver, receiveSmallSolver, prepareLargeSolver, receiveLargeSolver⟩

structure Installed (s : Image) : Prop where
  prepareSmall : s.prepare .smallSolver = prepareSmallSolver
  receiveSmall : s.receive .smallSolver = receiveSmallSolver
  prepareLarge : s.prepare .largeSolver = prepareLargeSolver
  receiveLarge : s.receive .largeSolver = receiveLargeSolver

end LinftySVP.Layered.Main.Impl.Dispatch
