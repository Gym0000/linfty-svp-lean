import LinftySVP.Layered.Enumeration.Impl.Amplify.Code

namespace LinftySVP.Layered.Enumeration.Impl.Small
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

/-- On the rank-one path the log address is the seventh payload word. Load
the old row before writing the three words of the opposite vector. -/
def appendOpposite : Ops :=
  [.const 12 0, .const 13 1, .const 14 2, .const 15 3, .const 25 7, .const 26 4,
    .add 40 0 25, .load 40 40,
    .add 41 40 26, .add 42 41 15,
    .load 43 41, .add 41 41 13, .load 44 41, .add 41 41 13, .load 45 41,
    .sub 43 12 43, .sub 45 12 45,
    .store 42 43, .add 42 42 13, .store 42 44, .add 42 42 13, .store 42 45,
    .add 41 40 13, .store 41 14]

def smallCode : SmallCode :=
  ⟨.seq (block appendOpposite) (Amplify.returnHandle 6)⟩

end LinftySVP.Layered.Enumeration.Impl.Small
