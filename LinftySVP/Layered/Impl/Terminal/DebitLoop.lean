import LinftySVP.Layered.Impl.Terminal.EndFuel
import LinftySVP.Layered.Impl.Terminal.TerminalIterations

/-! Combine any number of paid group and report iterations using the C11
balance in the original spill. Each backward jump and both instructions
of the final false branch are part of the common fuel. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose

theorem debit_loop (s : Image) (w : Window) (sp dst n cap : ℕ) (high : 256 < dst)
    (active : Memory → Prop) (flag : ∀ m, active m → 0 < m 4)
    (step : ∀ m, active m → ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ cap ∧
      ((u 4=0 ∧ ∃ (tag : ℤ) (ws : List ℤ), ws.length=n ∧ End.Input w dst ws tag u) ∨
        (active (u.update ctl 1) ∧ ((u.update ctl 1) (sp+3)).toNat < (m (sp+3)).toNat)))
    {m : Memory} (live : active m) :
    ∃ (u : Memory) (k : ℕ) (tag : ℤ) (ws : List ℤ), FuelPath (.whilePos 4 (firstBody s)) m u k ∧
      k ≤ ((m (sp+3)).toNat+1)*(cap+3)+3 ∧ ws.length=n ∧ End.Input w dst ws tag u := by
  generalize eq : (m (sp+3)).toNat=credit
  induction credit using Nat.strong_induction_on generalizing m with
  | h credit ih =>
    obtain ⟨v,j,pay,b,exit|more⟩ := step m live
    · obtain ⟨off,tag,ws,sz,info⟩ := exit
      let back := v.update ctl 1
      have stop : ¬0 < back 4 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,off]
      have tail := FuelPath.done (r := (4 : Fin 256)) (firstBody s) stop
      have least := Nat.le_mul_of_pos_left (cap+3) (Nat.succ_pos credit)
      change cap+3 ≤ (credit+1)*(cap+3) at least
      exact ⟨_,_,tag,ws,pay.more (flag m live) tail,by omega,sz,end_back (end_back info high) high⟩
    · obtain ⟨inv,less⟩ := more
      let back := v.update ctl 1
      let rest := (back (sp+3)).toNat
      have decrease : rest < credit := less.trans_le eq.le
      obtain ⟨u,k,tag,ws,tail,fuel,sz,info⟩ := ih rest decrease inv rfl
      have scale := Nat.mul_le_mul_right (cap+3) (Nat.succ_le_of_lt decrease)
      change (rest+1)*(cap+3) ≤ credit*(cap+3) at scale
      rw [Nat.succ_mul]
      exact ⟨u,_,tag,ws,pay.more (flag m live) tail,by omega,sz,info⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
