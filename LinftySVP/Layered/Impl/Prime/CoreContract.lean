import LinftySVP.Layered.Impl.Prime.Charge
import LinftySVP.Layered.Impl.Prime.Fibres

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

structure CoreEntry (a : Input) (ell : ℚ) (w : Window) (m : Memory) : Prop where
  regs : let Y := primeSearchLower a.B ell
         let T := primeTrials a.n Y
         Prepared Y T (mrRounds a.n T) (attempts a.n a.S) m
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi

end LinftySVP.Layered.Main.Impl.Prime
