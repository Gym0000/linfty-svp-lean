import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeEmpty

/-! The nonempty normalizer test reads precisely the last digit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def normalizeTest (slot : ℕ) : Block :=
  set 300 0 ⋙ branch (ar (len slot))
    (add 301 (ptr slot) (len slot) ⋙ dec 301 ⋙ load 302 301 1 ⋙
      raw [.lt (ar 300) (ar 302) oneReg] (by simp [Program.Deterministic]))
    (raw [] (by simp [Program.Deterministic]))

def normalizeFrame (slot : ℕ) : Finset ℕ :=
  {ar 300, ar 301, ar 302, ar (len slot)}

theorem normalizeFrame_off_register {slot j : ℕ}
    (hj : j ≠ 300 ∧ j ≠ 301 ∧ j ≠ 302 ∧ j ≠ len slot) :
    ar j ∉ normalizeFrame slot := by simpa [normalizeFrame, ar_eq_ar] using hj

theorem normalizeFrame_off_one (slot : ℕ) : oneReg ∉ normalizeFrame slot := by
  simp [normalizeFrame, one_ne_ar]

theorem normalizeFrame_off_lane (slot r i : ℕ) (hr : r < 2) :
    laneAddr r i ∉ normalizeFrame slot := by
  simp [normalizeFrame, (ar_ne_lane _ r i hr).symm]

theorem normalize_probe_trace (w p q B slot vp n : ℕ) (b : Bool) (C : Program)
    (hc : CallCodeAt C p ((normalizeTest slot).code p q)) (M : Memory)
    (hslot : slot < 50) (hp : M (ar (ptr slot)) = vp)
    (hn : M (ar (len slot)) = n + 1) (hd : M (laneAddr 1 (vp + n)) = digit b)
    (ho : M oneReg = 1) (hw : vp + (n + 1) < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 302 < B) :
    ∃ N, Trace w C B (normalizeFrame slot) p M 11 q N ∧
      N (ar 300) = (if b then 0 else 1) ∧ N (ar (len slot)) = M (ar (len slot)) := by
  let W := normalizeFrame slot
  let R := M.update (ar 300) 0
  let S := R.update (ar 301) (vp + (n + 1))
  let T := S.update (ar 301) (vp + n)
  let U := T.update (ar 302) (digit b)
  let N := U.update (ar 300) (if b then 0 else 1)
  have hb (j : ℕ) (hj : j ≤ 302) : ar j < B := by
    dsimp [ar, laneAddr] at hB ⊢; omega
  have hne : ptr slot ≠ 300 ∧ ptr slot ≠ 301 ∧ ptr slot ≠ 302 ∧
      len slot ≠ 300 ∧ len slot ≠ 301 ∧ len slot ≠ 302 := by dsimp [ptr, len]; omega
  have hzero : 0 < 2 ^ w := by positivity
  have ht0 : Trace w C B W p M 2 (p + 2) R :=
    set_trace w p _ B 300 0 C (Block.codeAt_left hc) W M (by simp [W, normalizeFrame])
      (hb _ (by omega)) hm ho hzero
  have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
  have hRn : R (ar (len slot)) ≠ 0 := by
    simp [R, Finsupp.update_apply, ar_eq_ar, hne, hn]
  have hcb := Block.codeAt_right (a := set 300 0) hc
  have hca := Block.branch_yes_codeAt hcb
  have hct := Block.codeAt_right (a := add 301 (ptr slot) (len slot)) hca
  have hcl := Block.codeAt_right (a := dec 301) hct
  have hcc := Block.codeAt_right (a := load 302 301 1) hcl
  have ht1 : Trace w C B W (p + 2 + 2) R 2 (p + 2 + 2 + 2) S := by
    apply raw_single_trace w _ _ B C _ _ (Block.codeAt_left hca) W R S (by simp [Ordinary])
    · simp [Instr.exec, R, S, Finsupp.update_apply, ar_eq_ar, hne, hp, hn,
        Nat.mod_eq_of_lt hw]
    · exact usedCells_update_le _ _ _ _ (ht0.bound hm) (hb _ (by omega))
    · exact outside_update _ _ _ _ (by simp [W, normalizeFrame])
    · simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
  have ht2 : Trace w C B W (p + 2 + 2 + 2) S 2 (p + 2 + 2 + 2 + 2) T := by
    apply raw_single_trace w _ _ B C _ _ (Block.codeAt_left hct) W S T (by simp [Ordinary])
    · simp [Instr.exec, T, S, Finsupp.update_apply, hSo]
    · exact usedCells_update_le _ _ _ _ (ht1.bound (ht0.bound hm)) (hb _ (by omega))
    · exact outside_update _ _ _ _ (by simp [W, normalizeFrame])
    · simp [T, Finsupp.update_apply, one_ne_ar, hSo]
  have hTo : T oneReg = 1 := by simp [T, Finsupp.update_apply, one_ne_ar, hSo]
  have hTd : T (laneAddr 1 (vp + n)) = digit b := by
    simp [T, S, R, Finsupp.update_apply, (ar_ne_lane _ 1 _ (by decide)).symm, hd]
  have ht3 : Trace w C B W (p + 2 + 2 + 2 + 2) T 2 (p + 2 + 2 + 2 + 2 + 2) U := by
    apply raw_single_trace w _ _ B C _ _ (Block.codeAt_left hcl) W T U (by simp [Ordinary])
    · have hTp : T (ar 301) = vp + n := by simp [T]
      change (_, T.update (ar 302) (T (laneAddr 1 (T (ar 301))))) = (_, U)
      rw [hTp, hTd]
    · exact usedCells_update_le _ _ _ _ (ht2.bound (ht1.bound (ht0.bound hm))) (hb _ (by omega))
    · exact outside_update _ _ _ _ (by simp [W, normalizeFrame])
    · simp [U, Finsupp.update_apply, one_ne_ar, hTo]
  have hUo : U oneReg = 1 := by simp [U, Finsupp.update_apply, one_ne_ar, hTo]
  have ht4 : Trace w C B W (p + 2 + 2 + 2 + 2 + 2) U 2 q N := by
    apply raw_single_trace w _ _ B C _ _ hcc W U N (by simp [Ordinary])
    · cases b <;> simp [Instr.exec, N, U, digit, Finsupp.update_apply, one_ne_ar, hTo]
    · exact usedCells_update_le _ _ _ _ (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm))))
        (hb _ (by omega))
    · exact outside_update _ _ _ _ (by simp [W, normalizeFrame])
    · simp [N, Finsupp.update_apply, one_ne_ar, hUo]
  have hy := ((ht1.trans ht2).trans ht3).trans ht4
  have ht := ht0.trans (Block.branch_yes_trace hcb hRn (ht0.bound hm) hy)
  exact ⟨N, ht, by simp [N], by simp [N, U, T, S, R, Finsupp.update_apply, ar_eq_ar, hne]⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
