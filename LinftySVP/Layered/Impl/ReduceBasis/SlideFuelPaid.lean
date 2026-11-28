import LinftySVP.Layered.Impl.ReduceBasis.SlidePaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

private theorem actionPaid {d} (v : View d) (a : Action) (U : Change d) (s : Ledger) (n : ℕ) :
    Paid (block a.ops) v.area (raw v U s.calls s.peak s.ops n)
      (raw v U s.calls s.peak (a.amount s.ops) (a.fuel n)) a.ops.length :=
  Paid.block (actionPath v a U s.calls s.peak s.ops n) (by cases a <;> simp [Action.ops,Named.Op.lower])

def reserve (n : ℕ) := 5+9*n


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
