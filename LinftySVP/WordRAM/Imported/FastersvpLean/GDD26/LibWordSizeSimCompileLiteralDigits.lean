import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize

/-! The literal's physical digit-writing loop, including allocated zero bits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def literalDigits (bs : List Bool) : Block :=
  bs.foldr (fun b rest =>
    set 300 (digit b) ⋙ store 112 1 300 ⋙ inc 112 ⋙ rest)
    (raw [] (by simp [Program.Deterministic]))

def literalWrites (f n : ℕ) : Finset ℕ :=
  {ar 112, ar 300} ∪ (Finset.Ico f (f + n)).image (laneAddr 1)

theorem literalWrites_register (f n j : ℕ) (hj : j = 112 ∨ j = 300) :
    ar j ∈ literalWrites f n := by
  apply Finset.mem_union_left
  simpa only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar] using hj

theorem literalWrites_data {f n a : ℕ} (ha : f ≤ a ∧ a < f + n) :
    laneAddr 1 a ∈ literalWrites f n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ha, rfl⟩)

theorem literalWrites_off_below {f n a : ℕ} (ha : a < f) :
    laneAddr 1 a ∉ literalWrites f n := by
  simp only [literalWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or, Finset.mem_image]
  refine ⟨⟨(ar_ne_lane 112 1 a (by decide)).symm,
    (ar_ne_lane 300 1 a (by decide)).symm⟩, ?_⟩
  rintro ⟨i, hi, he⟩
  have := Finset.mem_Ico.mp hi
  have := laneAddr_injective 1 he
  omega

theorem literalWrites_tail (f n : ℕ) :
    literalWrites (f + 1) n ⊆ literalWrites f (n + 1) := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ ha
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have := Finset.mem_Ico.mp hi
    exact literalWrites_data (by omega)

theorem literalWrites_off_register (f n j : ℕ) (hj : j ≠ 112 ∧ j ≠ 300) :
    ar j ∉ literalWrites f n := by
  simp only [literalWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or, Finset.mem_image]
  refine ⟨by simpa only [ar_eq_ar] using hj, ?_⟩
  rintro ⟨i, _, he⟩
  exact ar_ne_lane j 1 i (by decide) he.symm

theorem literalDigits_trace (w p q B f : ℕ) (C : Program)
    (bs : List Bool) (hc : CallCodeAt C p ((literalDigits bs).code p q))
    (M : Memory) (hf : M (ar 112) = f) (ho : M oneReg = 1)
    (hw : f + bs.length < 2 ^ w) (hm : usedCells M ≤ B)
    (hB : ar 300 < B) (harray : 3 * (f + bs.length) ≤ B) :
    ∃ N, Trace w C B (literalWrites f bs.length) p M
        (6 * bs.length + 1) q N ∧
      N (ar 112) = f + bs.length ∧ DigitsAt 1 bs f N := by
  induction bs generalizing p f M with
  | nil =>
      refine ⟨M, ?_, by simpa using hf, ?_⟩
      · exact Block.jump_trace w p q q B C hc _ M ho hm
      · intro i hi; simp at hi
  | cons b bs ih =>
      change CallCodeAt C p
        ((set 300 (digit b) ⋙ store 112 1 300 ⋙ inc 112 ⋙ literalDigits bs).code p q) at hc
      have hc0 := Block.codeAt_left (a := set 300 (digit b)) hc
      have hc1 := Block.codeAt_left (a := store 112 1 300)
        (Block.codeAt_right (a := set 300 (digit b)) hc)
      have hct := Block.codeAt_right (a := store 112 1 300)
        (Block.codeAt_right (a := set 300 (digit b)) hc)
      have hc2 := Block.codeAt_left (a := inc 112) hct
      have hc3 := Block.codeAt_right (a := inc 112) hct
      let W := literalWrites f (b :: bs).length
      let N0 := M.update (ar 300) (digit b)
      let N1 := N0.update (laneAddr 1 f) (digit b)
      let N2 := N1.update (ar 112) (f + 1)
      have h112 : ar 112 < B := by dsimp [ar, laneAddr] at hB ⊢; omega
      have hv : digit b < 2 ^ w := by
        have hd : digit b ≤ 1 := by cases b <;> decide
        simp only [List.length_cons] at hw
        omega
      have ht0 : Trace w C B W p M 2 (p + 2) N0 :=
        set_trace w p (p + 2) B 300 (digit b) C hc0 W M
          (literalWrites_register _ _ _ (Or.inr rfl)) hB hm ho hv
      have h0f : N0 (ar 112) = f := by
        simp [N0, Finsupp.update_apply, ar_eq_ar, hf]
      have h0one : N0 oneReg = 1 := by simp [N0, Finsupp.update_apply, one_ne_ar, ho]
      have hdata : laneAddr 1 f ∈ W := literalWrites_data (by simp)
      have hfb : laneAddr 1 f < B := by
        dsimp [laneAddr]; simp only [List.length_cons] at harray; omega
      have ht1 : Trace w C B W (p + 2) N0 2 (p + 2 + 2) N1 := by
        have ht := store_trace w (p + 2) (p + 2 + 2) B 112 1 300 C hc1 W N0
          (by decide) (by rw [h0f]; exact hdata) (by rw [h0f]; exact hfb)
          (ht0.bound hm) h0one
        simpa [h0f, N0, N1] using ht
      have h1f : N1 (ar 112) = f := by
        simp [N1, Finsupp.update_apply, ar_ne_lane, h0f]
      have h1one : N1 oneReg = 1 := by
        have he : oneReg ≠ laneAddr 1 f := by dsimp [oneReg, laneAddr]; omega
        simp [N1, Finsupp.update_apply, he, h0one]
      have ht2 : Trace w C B W (p + 2 + 2) N1 2 (p + 2 + 2 + 2) N2 := by
        have ht := inc_trace w _ _ B 112 C hc2 W N1
          (literalWrites_register _ _ _ (Or.inl rfl)) h112 (ht1.bound (ht0.bound hm)) h1one
          (by rw [h1f]; simp only [List.length_cons] at hw; omega)
        simpa only [h1f, set_length, store_length, inc_length] using ht
      have h2f : N2 (ar 112) = f + 1 := by simp [N2]
      have h2one : N2 oneReg = 1 := by simp [N2, Finsupp.update_apply, one_ne_ar, h1one]
      obtain ⟨N, ht3, hNf, hNd⟩ := ih _ (f + 1) hc3 N2 h2f h2one
        (by simp only [List.length_cons] at hw; omega)
        (ht2.bound (ht1.bound (ht0.bound hm)))
        (by simp only [List.length_cons] at harray; omega)
      have htrace := ((ht0.trans ht1).trans ht2).trans
        (ht3.weaken (literalWrites_tail f bs.length))
      refine ⟨N, ?_, ?_, ?_⟩
      · convert htrace using 1 <;> simp only [List.length_cons] <;> omega
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 bs.length] using hNf
      · intro i hi
        cases i with
        | zero =>
            rw [Nat.add_zero, ht3.outside _ (literalWrites_off_below (by omega))]
            simp [N2, N1, Finsupp.update_apply,
              (ar_ne_lane 112 1 f (by decide)).symm]
        | succ i =>
            simpa only [List.getElem_cons_succ, Nat.add_succ, Nat.succ_add, Nat.add_zero, Nat.add_assoc,
              Nat.add_comm 1 i] using hNd i (by simpa using hi)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
