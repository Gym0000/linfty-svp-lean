import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileScalar
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteral
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLoop

/-! Exact native-to-digit conversion for arbitrary native loop indices. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def nativeFrame (s f n : ℕ) : Finset ℕ :=
  literalFrame s f n ∪ {ar 301, ar 302}

theorem nativeFrame_register (s f n j : ℕ)
    (hj : j = 112 ∨ j = 300 ∨ j = ptr s ∨ j = len s ∨ j = 301 ∨ j = 302) :
    ar j ∈ nativeFrame s f n := by
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [nativeFrame, literalFrame, literalWrites]

theorem nativeFrame_off_one (s f n : ℕ) : oneReg ∉ nativeFrame s f n := by
  simp [nativeFrame, literalFrame_off_one, one_ne_ar]

theorem nativeFrame_off_register {s f n j : ℕ}
    (hj : j ≠ 112 ∧ j ≠ 300 ∧ j ≠ ptr s ∧ j ≠ len s ∧ j ≠ 301 ∧ j ≠ 302) :
    ar j ∉ nativeFrame s f n := by
  exact Finset.notMem_union.mpr ⟨literalFrame_off_register _ _ _ _
    ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1⟩, by simpa [ar_eq_ar] using hj.2.2.2.2⟩

theorem nativeFrame_off_below {s f n i : ℕ} (hi : i < f) :
    laneAddr 1 i ∉ nativeFrame s f n := by
  simp [nativeFrame, literalFrame_off_below hi, (ar_ne_lane _ 1 i (by decide)).symm]

theorem nativeFrame_tail (s f n : ℕ) :
    nativeFrame s (f + 1) n ⊆ nativeFrame s f (n + 1) := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_tail f n ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  · exact Finset.mem_union_right _ ha

theorem native_loop_trace (w p q B s : ℕ) (hs : s < 50) (C : Program)
    (hc : CallCodeAt C p
      ((loop (mov 301 300)
        (raw [.mod (ar 302) (ar 300) (ar 137), .div (ar 300) (ar 300) (ar 137)]
          (by simp [Program.Deterministic]) ⋙ store 112 1 302 ⋙ inc 112 ⋙ inc (len s))
        (ar 301)).code p q))
    (bs : List Bool) (hcanon : normalizeDigits bs = bs) :
    ∀ f l M, M (ar 300) = bitsToNat bs → M (ar 112) = f → M (ar (len s)) = l →
      M (ar 137) = 2 → M oneReg = 1 → f + bs.length < 2 ^ w →
      l + bs.length < 2 ^ w → usedCells M ≤ B → ar 344 < B →
      3 * (f + bs.length) ≤ B →
      ∃ N, Trace w C B (nativeFrame s f bs.length) p M (12 * bs.length + 4) q N ∧
        N (ar 112) = f + bs.length ∧ N (ar (len s)) = l + bs.length ∧
        DigitsAt 1 bs f N ∧
        ∀ j, j ≠ 112 → j ≠ 300 → j ≠ 301 → j ≠ 302 → j ≠ len s → N (ar j) = M (ar j) := by
  induction bs with
  | nil =>
      intro f l M hv hf hl h2 ho hw hwl hm hB ha
      have ht0 := mov_trace w p (p + 2) B 301 300 C (Block.loop_test_codeAt hc)
        (nativeFrame s f 0) M (nativeFrame_register _ _ _ _ (by simp))
        (digitScratch_bound hB (by decide)) hm ho
      simp only [hv, bitsToNat] at ht0
      have ht := Block.loop_stop_trace hc ht0 (by simp)
        (by simp [Finsupp.update_apply, one_ne_ar, ho]) (ht0.bound hm)
      have hlen : len s ≠ 301 := by dsimp [len]; omega
      refine ⟨_, ht, ?_, ?_, ?_, ?_⟩
      · simpa [Finsupp.update_apply, ar_eq_ar] using hf
      · simpa [Finsupp.update_apply, ar_eq_ar, hlen] using hl
      · intro i hi; simp at hi
      · intro j hj0 hj1 hj2 hj3 hj4
        simp [Finsupp.update_apply, ar_eq_ar, hj2]
  | cons b bs ih =>
      intro f l M hv hf hl h2 ho hw hwl hm hB ha
      have htail : normalizeDigits bs = bs := by
        cases ht : normalizeDigits bs with
        | nil =>
            cases b <;> simp_all [normalizeDigits]
        | cons c cs =>
            simpa only [normalizeDigits, ht, List.cons.injEq, true_and] using hcanon
      have hnz : bitsToNat (b :: bs) ≠ 0 := by
        intro hz
        rw [normalizeDigits_eq_bits, hz] at hcanon
        simp at hcanon
      let W := nativeFrame s f (b :: bs).length
      let R := M.update (ar 301) (bitsToNat (b :: bs))
      let S := (R.update (ar 302) (digit b)).update (ar 300) (bitsToNat bs)
      let T := S.update (laneAddr 1 f) (digit b)
      let U := T.update (ar 112) (f + 1)
      let V := U.update (ar (len s)) (l + 1)
      have hbreg (j : ℕ) (hj : j ≤ 302) : ar j < B := by
        dsimp [ar, laneAddr] at hB ⊢; omega
      have hlen : len s < 300 := by dsimp [len]; omega
      have hRo : R oneReg = 1 := by simp [R, Finsupp.update_apply, one_ne_ar, ho]
      have ht0 : Trace w C B W p M 2 (p + 2) R := by
        simpa only [hv, mov_length] using mov_trace w p _ B 301 300 C
          (Block.loop_test_codeAt hc) W M (nativeFrame_register _ _ _ _ (by simp))
          (hbreg _ (by omega)) hm ho
      have hbc := Block.loop_body_codeAt hc
      simp only [mov_length] at hbc
      have ht1 : Trace w C B W (p + 2 + 2) R 3 (p + 2 + 2 + 3) S := by
        have ht := Block.raw_trace _ _ w _ _ B C (Block.codeAt_left hbc)
          ({ar 302, ar 300} : Finset ℕ)
          (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl <;> simp [Direct])
          (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> exact hbreg _ (by omega)) R (ht0.bound hm)
          (by simp [directMemory, Instr.exec, Finsupp.update_apply, one_ne_ar, hRo])
        have he : directMemory w R
            [.mod (ar 302) (ar 300) (ar 137), .div (ar 300) (ar 300) (ar 137)] = S := by
          have hmod : bitsToNat (b :: bs) % 2 = digit b := by cases b <;> simp [bitsToNat, digit]
          have hdiv : bitsToNat (b :: bs) / 2 = bitsToNat bs := by
            cases b <;> simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte] <;> omega
          simp [directMemory, Instr.exec, S, R, Finsupp.update_apply, ar_eq_ar, hv, h2, hmod, hdiv]
        rw [he] at ht
        exact ht.weaken (by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact nativeFrame_register _ _ _ _ (by simp))
      have hSo : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hRo]
      have hSf : S (ar 112) = f := by simp [S, R, Finsupp.update_apply, ar_eq_ar, hf]
      have hc2 := Block.codeAt_right hbc
      change CallCodeAt C (p + 2 + 2 + 3)
        ((store 112 1 302 ⋙ inc 112 ⋙ inc (len s)).code (p + 2 + 2 + 3) p) at hc2
      have ht2 : Trace w C B W (p + 2 + 2 + 3) S 2 (p + 2 + 2 + 3 + 2) T := by
        simpa only [hSf, show S (ar 302) = digit b by simp [S, Finsupp.update_apply, ar_eq_ar],
          store_length] using store_trace w _ _ B 112 1 302 C (Block.codeAt_left hc2) W S
          (by decide) (by
            rw [hSf]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (by simp))))
          (by dsimp [laneAddr]; simp only [List.length_cons] at ha; omega)
          (ht1.bound (ht0.bound hm)) hSo
      have hTo : T oneReg = 1 := (ht2.outside _ (nativeFrame_off_one _ _ _)).trans hSo
      have hTf : T (ar 112) = f := by simp [T, Finsupp.update_apply, ar_ne_lane, hSf]
      have hc3 := Block.codeAt_right hc2
      simp only [store_length] at hc3
      have ht3 : Trace w C B W (p + 2 + 2 + 3 + 2) T 2 (p + 2 + 2 + 3 + 2 + 2) U := by
        simpa only [hTf, inc_length] using inc_trace w _ _ B 112 C (Block.codeAt_left hc3) W T
          (nativeFrame_register _ _ _ _ (by simp)) (hbreg _ (by omega))
          (ht2.bound (ht1.bound (ht0.bound hm))) hTo
          (by rw [hTf]; simp only [List.length_cons] at hw; omega)
      have hUo : U oneReg = 1 := (ht3.outside _ (nativeFrame_off_one _ _ _)).trans hTo
      have hUl : U (ar (len s)) = l := by
        simp [U, T, S, R, Finsupp.update_apply, ar_eq_ar, ar_ne_lane,
          show len s ≠ 112 by dsimp [len]; omega,
          show len s ≠ 300 by omega, show len s ≠ 301 by omega,
          show len s ≠ 302 by omega, hl]
      have ht4 : Trace w C B W (p + 2 + 2 + 3 + 2 + 2) U 2 p V := by
        simpa only [hUl, inc_length] using inc_trace w _ p B (len s) C (Block.codeAt_right hc3) W U
          (nativeFrame_register _ _ _ _ (by simp)) (hbreg _ (by omega))
          (ht3.bound (ht2.bound (ht1.bound (ht0.bound hm)))) hUo
          (by rw [hUl]; simp only [List.length_cons] at hwl; omega)
      have htBody := ((ht1.trans ht2).trans ht3).trans ht4
      have htRound := Block.loop_round_trace hc ht0
        (by simpa [R] using hnz) (ht0.bound hm) htBody
      have hVo : V oneReg = 1 := (htBody.outside _ (nativeFrame_off_one _ _ _)).trans hRo
      obtain ⟨N, ht5, hNf, hNl, hNd, hNreg⟩ := ih htail (f + 1) (l + 1) V
        (by simp [V, U, T, S, Finsupp.update_apply, ar_eq_ar, ar_ne_lane,
          show 300 ≠ len s by omega])
        (by simp [V, U, Finsupp.update_apply, ar_eq_ar, show 112 ≠ len s by dsimp [len]; omega])
        (by simp [V])
        (by simp [V, U, T, S, R, Finsupp.update_apply, ar_eq_ar, ar_ne_lane,
          show 137 ≠ len s by dsimp [len]; omega, h2])
        hVo (by simp only [List.length_cons] at hw; omega)
        (by simp only [List.length_cons] at hwl; omega)
        (htBody.bound (ht0.bound hm)) hB
        (by simp only [List.length_cons] at ha; omega)
      refine ⟨N, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hNf,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hNl, ?_, ?_⟩
      · convert htRound.trans (ht5.weaken (nativeFrame_tail s f bs.length)) using 1 <;>
          simp only [List.length_cons] <;> omega
      · intro i hi
        cases i with
        | zero =>
            rw [Nat.add_zero, ht5.outside _ (nativeFrame_off_below (by omega))]
            simp [V, U, T, Finsupp.update_apply, (ar_ne_lane _ 1 f (by decide)).symm]
        | succ i =>
            simpa only [List.getElem_cons_succ, Nat.add_succ, Nat.succ_add, Nat.add_assoc,
              Nat.add_comm 1 i] using hNd i (by simpa using hi)
      · intro j hj0 hj1 hj2 hj3 hj4
        rw [hNreg j hj0 hj1 hj2 hj3 hj4]
        simp [V, U, T, S, R, Finsupp.update_apply, ar_eq_ar, ar_ne_lane,
          hj0, hj1, hj2, hj3, hj4]

/-- Every native number is exported as its complete canonical digit array. -/
theorem number_trace (w p q B s r f v : ℕ) (C : Program)
    (hc : CallCodeAt C p ((number s r).code p q)) (M : Memory)
    (hs : s < 50) (hr : r ≠ ptr s ∧ r ≠ len s)
    (hf : M (ar 112) = f) (hv : M (ar r) = v)
    (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + v.bits.length < 2 ^ w) (hl : v.bits.length < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + v.bits.length) ≤ B) :
    ∃ N, Trace w C B (nativeFrame s f v.bits.length) p M (12 * v.bits.length + 10) q N ∧
      N (ar (ptr s)) = f ∧ N (ar (len s)) = v.bits.length ∧
      N (ar 112) = f + v.bits.length ∧ DigitsAt 1 v.bits f N := by
  let R := M.update (ar (ptr s)) f
  let S := R.update (ar (len s)) 0
  let T := S.update (ar 300) v
  let W := nativeFrame s f v.bits.length
  have hp : ptr s < 300 := by dsimp [ptr]; omega
  have hn : len s < 300 := by dsimp [len]; omega
  have ht0 : Trace w C B W p M 2 (p + 2) R := by
    simpa only [hf, mov_length] using mov_trace w p _ B (ptr s) 112 C
      (Block.codeAt_left hc) W M (nativeFrame_register _ _ _ _ (by simp))
      (digitScratch_bound hB (by omega)) hm ho
  have hRo : R oneReg = 1 := (ht0.outside _ (nativeFrame_off_one _ _ _)).trans ho
  have hc1 := Block.codeAt_right hc
  have ht1 : Trace w C B W (p + 2) R 2 (p + 2 + 2) S :=
    set_trace w _ _ B (len s) 0 C (Block.codeAt_left hc1) W R
      (nativeFrame_register _ _ _ _ (by simp)) (digitScratch_bound hB (by omega))
      (ht0.bound hm) hRo (by positivity)
  have hSo : S oneReg = 1 := (ht1.outside _ (nativeFrame_off_one _ _ _)).trans hRo
  have hSv : S (ar r) = v := by
    simp [S, R, Finsupp.update_apply, ar_eq_ar, hr.1, hr.2, hv]
  have hc2 := Block.codeAt_right hc1
  have ht2 : Trace w C B W (p + 2 + 2) S 2 (p + 2 + 2 + 2) T := by
    simpa only [hSv, mov_length, set_length] using mov_trace w _ _ B 300 r C
      (Block.codeAt_left hc2) W S (nativeFrame_register _ _ _ _ (by simp))
      (digitScratch_bound hB (by omega)) (ht1.bound (ht0.bound hm)) hSo
  have htPre := (ht0.trans ht1).trans ht2
  have hTo : T oneReg = 1 := (htPre.outside _ (nativeFrame_off_one _ _ _)).trans ho
  have hTf : T (ar 112) = f := by
    simp [T, S, R, Finsupp.update_apply, ar_eq_ar,
      show 112 ≠ ptr s by dsimp [ptr]; omega,
      show 112 ≠ len s by dsimp [len]; omega, hf]
  obtain ⟨N, ht3, hNf, hNn, hNd, hNreg⟩ := native_loop_trace w _ q B s hs C
    (Block.codeAt_right hc2) v.bits (by simp [normalizeDigits_eq_bits, bitsToNat_bits]) f 0 T
    (by simp [T, bitsToNat_bits]) hTf
    (by simp [T, S, Finsupp.update_apply, ar_eq_ar, show len s ≠ 300 by omega])
    (by simp [T, S, R, Finsupp.update_apply, ar_eq_ar,
      show 137 ≠ ptr s by dsimp [ptr]; omega,
      show 137 ≠ len s by dsimp [len]; omega, h2])
    hTo hw (by simpa using hl) (htPre.bound hm) hB ha
  refine ⟨N, ?_, ?_, by simpa using hNn, hNf, hNd⟩
  · convert htPre.trans ht3 using 1 <;> omega
  · rw [hNreg (ptr s) (by dsimp [ptr]; omega) (by omega) (by omega) (by omega)
      (by dsimp [ptr, len]; omega)]
    simp [T, S, R, Finsupp.update_apply, ar_eq_ar,
      show ptr s ≠ 300 by omega, show ptr s ≠ len s by dsimp [ptr, len]; omega]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
