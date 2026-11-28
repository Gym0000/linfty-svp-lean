import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameArith

/-! Symbolic laws for natural frame arithmetic. Only initialized operands
are read. Scratch may be dirty and writes preserve the other frame fields. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel MV SlideSteps

inductive Action where
  | skip
  | literal (dst n : ℕ)
  | copy (dst src : ℕ)
  | binary (op : Bin) (dst a b : ℕ)
  | seq (a b : Action)

def Action.text : Action → Text
  | .skip => .skip
  | .literal i n => SlideWorkspace.set i n
  | .copy i j => SlideWorkspace.move i j
  | .binary k i a b =>
    match k with
    | .add => SlideWorkspace.addSlot i a b | .mul => SlideWorkspace.mulSlot i a b
    | .twiceMul => SlideWorkspace.twoWords i a b | .sub => SlideWorkspace.subNat i a b
  | .seq a b => .seq a.text b.text

def number (h : Store) (i : ℕ) := (h i).getD 0 |>.toNat
def present (h : Store) (i : ℕ) := h i=some (number h i : ℤ)
def Bin.natValue : Bin → ℕ → ℕ → ℕ
  | .add,x,y => x+y | .mul,x,y => x*y | .twiceMul,x,y => 2*(x*y) | .sub,x,y => x-y

def Action.eval : Action → Store → Store
  | .skip,h => h
  | .literal i n,h => Put h i n
  | .copy i j,h => Put h i (number h j)
  | .binary k i a b,h => Put h i (k.natValue (number h a) (number h b))
  | .seq a b,h => b.eval (a.eval h)

def Action.ready : Action → Store → Prop
  | .skip,_ => True
  | .literal i _,_ => i<SlideCalls.frameWords
  | .copy i j,h => i<SlideCalls.frameWords ∧ present h j
  | .binary _ i a b,h => i<SlideCalls.frameWords ∧ present h a ∧ present h b
  | .seq a b,h => a.ready h ∧ b.ready (a.eval h)

theorem Action.run (a : Action) (fp : ℕ) (hp : 257<fp) (h : Store) (ok : a.ready h) :
    SlideSteps.Fragment a.text (area fp) (At fp h) (At fp (a.eval h)) := by
  induction a generalizing h with
  | skip => exact SlideSwitch.skip _ _
  | literal i n => exact set i n ok
  | copy i j => exact move i j _ hp ok.2 ok.1
  | binary k i a b =>
    have f := bin (h := h) k i a b _ _ hp ok.2.1 ok.2.2 ok.1
    cases k <;> exact f
  | seq a b ia ib => exact (ia h ok.1).seq (ib _ ok.2)

def actions (xs : List Action) : Action := xs.foldr .seq .skip
def allocate (out size : ℕ) : Action := .seq (.copy out 11) (.binary .add 11 11 size)
def matrix (out m d : ℕ) : Action := .seq (.binary .twiceMul 50 m d) (allocate out 50)
def compactSquare (out d : ℕ) : Action := .seq (.binary .mul 50 d d) (allocate out 50)
def beginAction : Action := actions [.literal 12 0,.literal 13 0,.literal 17 0,.literal 40 0,.literal 41 1]

@[simp] theorem present_nat {s : Store} {i n : ℕ} (h : s i=some (n : ℤ)) : present s i := by
  simp [present,number,h]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
