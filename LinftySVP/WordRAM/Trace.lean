import LinftySVP.WordRAM.Multiword
import LinftySVP.WordRAM.Simulation

/-! # Deterministic arithmetic traces inside random caller programs

The ambient program can contain random instructions elsewhere. A certified
ordinary block has a pure actual execution law, exact charged time and a dense
peak bound. This avoids imposing global determinism on randomized callers.
-/

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

private theorem ordinary_step (w : ℕ) (C : Program) (s : State) (i : Instr)
    (hh : s.halted = false) (hc : C[s.pc]? = some i) (hi : Ordinary i) :
    step w C s = PMF.pure (s.advance w (i.exec w s.pc s.mem).1 (i.exec w s.pc s.mem).2 false) := by
  cases i <;> simp_all [step, stepO, Ordinary]

/-- Pure law for a certified arithmetic block, even when other caller branches
use fair bits. The complete caller memory and prior peak are retained. -/
theorem trace_run_pmf {w C capacity writes p m n q out}
    (tr : Trace w C capacity writes p m n q out) (s : State)
    (hp : s.pc = p) (hh : s.halted = false) (hm : s.mem = m) :
    ∃ t, run w C n s = PMF.pure t ∧ t.pc = q ∧ t.halted = false ∧ t.mem = out ∧
      t.time = s.time + n ∧ t.peak ≤ max s.peak (w * capacity) := by
  induction tr generalizing s with
  | nil p m => exact ⟨s, rfl, hp, hh, hm, by omega, le_max_left _ _⟩
  | @cons p m next intermediate q out n i hc hi he hcap hf rest ih =>
    have hstep := ordinary_step w C s i hh (by simpa only [hp] using hc) hi
    rw [hp, hm, he] at hstep
    let u := s.advance w next intermediate false
    obtain ⟨t, ht, htpc, hthalt, htmem, httime, htpeak⟩ := ih u rfl rfl rfl
    refine ⟨t, ?_, htpc, hthalt, htmem, ?_, ?_⟩
    · change (step w C s).bind (run w C n) = _
      rw [hstep, PMF.pure_bind]
      exact ht
    · dsimp only [u, State.advance] at httime
      omega
    · have hb : spaceBits w intermediate ≤ w * capacity := Nat.mul_le_mul_left w hcap
      apply htpeak.trans
      dsimp only [u, State.advance]
      exact max_le (max_le (le_max_left _ _) (hb.trans (le_max_right _ _))) (le_max_right _ _)

end LinftySVP.WordRAM
