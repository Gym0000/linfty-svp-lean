import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileScalar

/-! The scalar selection arms used by maximum length and comparison. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem branch_mov_trace (w p q B r d a : ℕ) (C : Program)
    (hc : CallCodeAt C p ((branch r (mov d a) (raw [] (by simp [Program.Deterministic]))).code p q))
    (W : Finset ℕ) (M : Memory) (hd : ar d ∈ W) (hb : ar d < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) :
    Trace w C B W p M 3 q (if M r ≠ 0 then M.update (ar d) (M (ar a)) else M) := by
  by_cases hr : M r ≠ 0
  · simpa only [ite_eq_left hr] using Block.branch_yes_trace hc hr hm
      (mov_trace w _ q B d a C (Block.branch_yes_codeAt hc) W M hd hb hm ho)
  · simpa only [ite_eq_right hr] using Block.branch_no_trace hc (by omega) ho hm
      (Block.jump_trace w _ q q B C (Block.branch_no_codeAt hc) W M ho hm)

theorem branch_set_trace (w p q B r d v : ℕ) (C : Program)
    (hc : CallCodeAt C p ((branch r (set d v) (raw [] (by simp [Program.Deterministic]))).code p q))
    (W : Finset ℕ) (M : Memory) (hd : ar d ∈ W) (hb : ar d < B)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1) (hv : v < 2 ^ w) :
    Trace w C B W p M 3 q (if M r ≠ 0 then M.update (ar d) v else M) := by
  by_cases hr : M r ≠ 0
  · simpa only [ite_eq_left hr] using Block.branch_yes_trace hc hr hm
      (set_trace w _ q B d v C (Block.branch_yes_codeAt hc) W M hd hb hm ho hv)
  · simpa only [ite_eq_right hr] using Block.branch_no_trace hc (by omega) ho hm
      (Block.jump_trace w _ q q B C (Block.branch_no_codeAt hc) W M ho hm)

theorem maxLength_trace (w p q B r x y : ℕ) (C : Program)
    (hc : CallCodeAt C p ((maxLength r x y).code p q)) (M : Memory)
    (hr : 310 ≤ r ∧ r ≤ 344) (hx : x < 50) (hy : y < 50)
    (hm : usedCells M ≤ B) (ho : M oneReg = 1)
    (hB : ar 344 < B) :
    ∃ N, Trace w C B digitScratch p M 7 q N ∧
      N (ar r) = max (M (ar (len x))) (M (ar (len y))) := by
  have ht0 := mov_trace w p _ B r (len x) C (Block.codeAt_left hc) digitScratch M
    (digitScratch_mem (by omega)) (digitScratch_bound hB (by omega)) hm ho
  let R := M.update (ar r) (M (ar (len x)))
  have hRo : R oneReg = 1 := (ht0.outside _ digitScratch_off_one).trans ho
  have hcTail := Block.codeAt_right (a := mov r (len x)) hc
  have ht1 := less_trace w _ _ B 301 (len x) (len y) C (Block.codeAt_left hcTail)
    digitScratch R (digitScratch_mem (by omega)) (digitScratch_bound hB (by omega)) (ht0.bound hm) hRo
  let S := R.update (ar 301) (if R (ar (len x)) < R (ar (len y)) then 1 else 0)
  have ht2 := branch_mov_trace w _ q B (ar 301) r (len y) C (Block.codeAt_right hcTail)
    digitScratch S (digitScratch_mem (by omega)) (digitScratch_bound hB (by omega))
    (ht1.bound (ht0.bound hm)) ((ht1.outside _ digitScratch_off_one).trans hRo)
  refine ⟨_, (ht0.trans ht1).trans ht2, ?_⟩
  have hne : len x ≠ r ∧ len y ≠ r ∧ len x ≠ 301 ∧ len y ≠ 301 := by dsimp [len]; omega
  by_cases hl : M (ar (len x)) < M (ar (len y))
  · simp [S, R, Finsupp.update_apply, ar_eq_ar, hne, hl, Nat.max_eq_right hl.le]
  · simp [S, R, Finsupp.update_apply, ar_eq_ar, hne, hl, show r ≠ 301 by omega,
      Nat.max_eq_left (by omega : M (ar (len y)) ≤ M (ar (len x)))]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
