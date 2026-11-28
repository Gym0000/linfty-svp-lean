import LinftySVP.Layered.Impl.Terminal.GuardHalts
import LinftySVP.Layered.Impl.Terminal.OriginalBudget

/-! Uniform stopping fuel from the represented nonempty terminal packet
through setup and the first reservation, with the parked state of that return. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit Compose Model

def AfterFirst (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B) (m : Memory) : Prop :=
  let p := Request.terminal (a := a) d z xs ys b
  let c := childWindow p w (Site.spill p)
  let best := (Layout.areas (Frame.spill p w) a.n xs.length ys.length).incumbent
  let cost := (1+xs.length+ys.length)*overhead a.n a.S
  ∃ before, Layout.GuardReady a w d z xs ys b before ∧
    Budget.ReturnState p w c best (2*a.n) (Wcap a.n a.S) cost before m ∧ m 3=1 ∧ m 25=0

end LinftySVP.Layered.Main.Impl.Terminal.Termination
