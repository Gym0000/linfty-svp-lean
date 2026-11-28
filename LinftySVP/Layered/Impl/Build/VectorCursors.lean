import LinftySVP.Layered.Impl.Build.PageTrace
import LinftySVP.Layered.Impl.Build.NodeEntry

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Words

def rhsSetup : Ops := [Controller.copy 194 178,Controller.copy 195 160,Controller.copy 196 44,Controller.copy 197 40]

theorem rhsSetup_path {w : Window} {m : Memory} (p q o n : ℕ) (zero : m 149 = 0)
    (v0 : m 178 = p) (v1 : m 160 = q) (v2 : m 44 = o) (v3 : m 40 = n)
    (room : p ≤ w.hi ∧ q ≤ w.hi ∧ o ≤ w.hi ∧ n ≤ w.hi) (hi : ctl < w.hi) :
    ∃ u, Steps w (block rhsSetup) m u 4 ∧ SameOutside ({194,195,196,197} : Finset ℕ) m u ∧
      u 194 = p ∧ u 195 = q ∧ u 196 = o ∧ u 197 = n := by
  let tr : List Instruction := [.add 194 178 149 p 0,.add 195 160 149 q 0,.add 196 44 149 o 0,.add 197 40 149 n 0]
  have ok : PageTrace.check w {194,195,196,197} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,zero,v0,v1,v2,v3] <;> omega
  obtain ⟨path,fr,out⟩ := PageTrace.run hi ok
  exact ⟨_,path,fr,out.1 194,out.1 195,out.1 196,out.1 197⟩

def maskSetup : Ops := [Controller.copy 194 48,Controller.copy 197 40]

theorem maskSetup_path {w : Window} {m : Memory} (p q : ℕ) (zero : m 149 = 0)
    (v0 : m 48 = p) (v1 : m 40 = q)
    (room : p ≤ w.hi ∧ q ≤ w.hi) (hi : ctl < w.hi) :
    ∃ u, Steps w (block maskSetup) m u 2 ∧ SameOutside ({194,197} : Finset ℕ) m u ∧
      u 194 = p ∧ u 197 = q := by
  let tr : List Instruction := [.add 194 48 149 p 0,.add 197 40 149 q 0]
  have ok : PageTrace.check w {194,197} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,zero,v0,v1] <;> omega
  obtain ⟨path,fr,out⟩ := PageTrace.run hi ok
  exact ⟨_,path,fr,out.1 194,out.1 197⟩

def outputSetup : Ops := [Controller.copy 194 43,Controller.copy 195 44,Controller.copy 185 179,Controller.copy 197 40]

theorem outputSetup_path {w : Window} {m : Memory} (p q o n : ℕ) (zero : m 149 = 0)
    (v0 : m 43 = p) (v1 : m 44 = q) (v2 : m 179 = o) (v3 : m 40 = n)
    (room : p ≤ w.hi ∧ q ≤ w.hi ∧ o ≤ w.hi ∧ n ≤ w.hi) (hi : ctl < w.hi) :
    ∃ u, Steps w (block outputSetup) m u 4 ∧ SameOutside ({194,195,185,197} : Finset ℕ) m u ∧
      u 194 = p ∧ u 195 = q ∧ u 185 = o ∧ u 197 = n := by
  let tr : List Instruction := [.add 194 43 149 p 0,.add 195 44 149 q 0,.add 185 179 149 o 0,.add 197 40 149 n 0]
  have ok : PageTrace.check w {194,195,185,197} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,zero,v0,v1,v2,v3] <;> omega
  obtain ⟨path,fr,out⟩ := PageTrace.run hi ok
  exact ⟨_,path,fr,out.1 194,out.1 195,out.1 185,out.1 197⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
