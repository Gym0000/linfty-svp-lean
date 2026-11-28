import LinftySVP.WordRAM.Calls

/-! # Reusing a target call under a stronger source invariant

This adapter keeps the emitted code and the entire random stopping law. Adding
source-side facts to a caller's invariant never requires reproving a target
trace, a continuation equation or physical resource accounting.
-/

noncomputable section

namespace LinftySVP.WordRAM

theorem map_eq_pure_of_support {α β : Type*} (p : PMF α) (f : α → β) (value : β)
    (h : ∀ a ∈ p.support, f a = value) : p.map f = PMF.pure value := by
  calc
    p.map f = p.map (Function.const α value) := by
      ext b
      simp only [PMF.map_apply]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ p.support
      · rw [h a ha]
        rfl
      · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
        simp only [hz]
        split_ifs <;> rfl
    _ = _ := PMF.map_const _ _

namespace Call

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

def restrict {w capacity : ℕ} {body : Body} {pre : Memory → Prop}
    (c : Call w capacity body pre) (stronger : Memory → Prop)
    (implies : ∀ m, stronger m → pre m) : Call w capacity body stronger where
  law := c.law
  steps := c.steps
  within p q s hs := c.within p q s (implies s.mem hs)
  returns p q s hs := c.returns p q s (implies s.mem hs)
  resources p q s hs := c.resources p q s (implies s.mem hs)
  live p q s hs := c.live p q s (implies s.mem hs)
  correct p q C s fuel hs := c.correct p q C s fuel (implies s.mem hs)

end Call
end LinftySVP.WordRAM
