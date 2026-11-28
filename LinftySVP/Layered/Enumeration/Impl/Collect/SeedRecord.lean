import LinftySVP.Layered.Enumeration.Impl.Collect.Norm
import LinftySVP.Layered.Enumeration.Impl.Collect.Copy

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical

set_option linter.unusedSimpArgs false

theorem logBounds (p : Prices) (a : Input) :
    257 < p.logBase a ∧ p.logBase a+4+3*a.n ≤ p.indexA a ∧ p.indexA a < (p.window a).hi := by
  have mul := Nat.mul_le_mul_right (3*a.n) (show 1 ≤ p.slots a by unfold Prices.slots; omega)
  refine ⟨by unfold Prices.logBase cap; omega,?_,(p.handle_addresses_lt a).2.1⟩
  unfold Prices.indexA; omega

def journalHeader (first used : ℕ) (r : ℚ) : List ℤ := [(first : ℤ),(used : ℤ)] ++ wordsQ r

theorem seedHeader_io {W : Window} {b : ℕ} {m : Memory} (rho : ℚ)
    (lo : 257 < b) (hi : b+4 ≤ W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (four : m 142 = 4) (logEq : m 113 = b)
    (num : m 23 = rho.num) (den : m 24 = rho.den)
    (numW : bits rho.num ≤ (W.env 0).width) (denW : addressBits rho.den ≤ (W.env 0).width) :
    ∃ u, Steps W (block seedHeader) m u 8 ∧
      SameOutside ({119,120,123} ∪ Finset.Ico b (b+4)) m u ∧
      u 119 = (b+4 : ℕ) ∧ Stored u b (journalHeader 0 1 rho) := by
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ b := by omega
  have hne' (r k : ℕ) (hr : r ≤ 257) : r ≠ b + k := by omega
  have t0 : ((b : ℤ)+1).toNat = b+1 := by omega
  have t1 : ((b : ℤ)+1+1).toNat = b+2 := by omega
  have t2 : ((b : ℤ)+1+1+1).toNat = b+3 := by omega
  have ta : ((b : ℤ)+2).toNat = b+2 := by omega
  have tb : ((b : ℤ)+3).toNat = b+3 := by omega
  have safe : safeBlock W seedHeader m := by
    collect_eval [seedHeader,one,zero,four,logEq,num,den,numW,denW,t0,t1,t2,ta,tb,hne,hne',Nat.reduceLeDiff]
    all_goals (try split) <;> first | omega | (apply addressWord; omega) | (apply intAddressWord <;> omega)
  let d : Finset ℕ := {119,120,123} ∪ Finset.Ico b (b+4)
  have writes : writesIn d seedHeader m := by
    collect_eval [d,seedHeader,one,zero,four,logEq,num,den,t0,t1,t2,ta,tb,hne,hne',Nat.reduceLeDiff]
    all_goals (try split) <;> omega
  refine ⟨evalBlock seedHeader m,Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  · collect_eval [seedHeader,one,zero,four,logEq,num,den,t0,t1,t2,ta,tb,hne,hne',Nat.reduceLeDiff]
    all_goals (try split) <;> omega
  · intro i h
    have k : i < 4 := h
    interval_cases i <;> (
      collect_eval [journalHeader,wordsQ,seedHeader,one,zero,four,logEq,num,den,t0,t1,t2,ta,tb,hne,hne',Nat.reduceLeDiff]
      all_goals (try split) <;> omega)

end LinftySVP.Layered.Enumeration.Impl.Collect
