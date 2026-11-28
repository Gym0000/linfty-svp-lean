import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileLiteralDigits

/-! Full executable literals: descriptor setup and every physical digit write. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def literalFrame (s f n : ℕ) : Finset ℕ :=
  literalWrites f n ∪ {ar (ptr s), ar (len s)}

theorem literalFrame_off_one (s f n : ℕ) : oneReg ∉ literalFrame s f n := by
  simp only [literalFrame, literalWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or, Finset.mem_image]
  refine ⟨⟨⟨one_ne_ar _, one_ne_ar _⟩, ?_⟩, one_ne_ar _, one_ne_ar _⟩
  rintro ⟨i, _, he⟩
  dsimp [oneReg, laneAddr] at he
  omega

theorem literalFrame_off_register (s f n j : ℕ)
    (hj : j ≠ 112 ∧ j ≠ 300 ∧ j ≠ ptr s ∧ j ≠ len s) :
    ar j ∉ literalFrame s f n := by
  simp only [literalFrame, Finset.mem_union, not_or, Finset.mem_insert,
    Finset.mem_singleton, ar_eq_ar]
  exact ⟨literalWrites_off_register f n j ⟨hj.1, hj.2.1⟩, hj.2.2⟩

theorem literalFrame_off_below {s f n a : ℕ} (ha : a < f) :
    laneAddr 1 a ∉ literalFrame s f n := by
  simp only [literalFrame, Finset.mem_union, not_or, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨literalWrites_off_below ha, (ar_ne_lane _ 1 a (by decide)).symm,
    (ar_ne_lane _ 1 a (by decide)).symm⟩

theorem literal_trace (w p q B s f n : ℕ) (C : Program)
    (hc : CallCodeAt C p ((literal s n).code p q)) (M : Memory)
    (hs : s < 50) (hf : M (ar 112) = f) (ho : M oneReg = 1)
    (hw : f + n.bits.length < 2 ^ w) (hm : usedCells M ≤ B)
    (hB : ar 300 < B) (harray : 3 * (f + n.bits.length) ≤ B) :
    ∃ N, Trace w C B (literalFrame s f n.bits.length) p M
        (6 * n.bits.length + 5) q N ∧
      N (ar (ptr s)) = f ∧ N (ar (len s)) = n.bits.length ∧
      N (ar 112) = f + n.bits.length ∧ DigitsAt 1 n.bits f N := by
  have hptr : ptr s ≠ 112 ∧ ptr s ≠ 300 := by dsimp [ptr]; omega
  have hlen : len s ≠ 112 ∧ len s ≠ 300 := by dsimp [len]; omega
  have hpl : ptr s ≠ len s := by dsimp [ptr, len]; omega
  have hbp : ar (ptr s) < B := by dsimp [ptr, ar, laneAddr] at hB ⊢; omega
  have hbl : ar (len s) < B := by dsimp [len, ar, laneAddr] at hB ⊢; omega
  change CallCodeAt C p
    ((mov (ptr s) 112 ⋙ set (len s) n.bits.length ⋙ literalDigits n.bits).code p q) at hc
  have hc0 := Block.codeAt_left (a := mov (ptr s) 112) hc
  have hct := Block.codeAt_right (a := mov (ptr s) 112) hc
  have hc1 := Block.codeAt_left (a := set (len s) n.bits.length) hct
  have hc2 := Block.codeAt_right (a := set (len s) n.bits.length) hct
  let W := literalFrame s f n.bits.length
  let N0 := M.update (ar (ptr s)) f
  let N1 := N0.update (ar (len s)) n.bits.length
  have hpW : ar (ptr s) ∈ W := Finset.mem_union_right _ (by simp)
  have hlW : ar (len s) ∈ W := Finset.mem_union_right _ (by simp)
  have ht0 : Trace w C B W p M 2 (p + 2) N0 := by
    simpa only [hf] using mov_trace w p (p + 2) B (ptr s) 112 C hc0 W M hpW hbp hm ho
  have h0one : N0 oneReg = 1 := by simp [N0, Finsupp.update_apply, one_ne_ar, ho]
  have ht1 : Trace w C B W (p + 2) N0 2 (p + 2 + 2) N1 :=
    set_trace w _ _ B (len s) n.bits.length C hc1 W N0 hlW hbl
      (ht0.bound hm) h0one (by omega)
  have h1f : N1 (ar 112) = f := by
    simp [N1, N0, Finsupp.update_apply, ar_eq_ar, Ne.symm hptr.1, Ne.symm hlen.1, hf]
  have h1one : N1 oneReg = 1 := by simp [N1, Finsupp.update_apply, one_ne_ar, h0one]
  obtain ⟨N, ht2, hNf, hNd⟩ := literalDigits_trace w _ q B f C n.bits hc2 N1 h1f h1one hw
    (ht1.bound (ht0.bound hm)) hB harray
  have htrace := (ht0.trans ht1).trans (ht2.weaken (Finset.subset_union_left))
  refine ⟨N, ?_, ?_, ?_, hNf, hNd⟩
  · convert htrace using 1 <;> omega
  · rw [ht2.outside _ (literalWrites_off_register _ _ _ hptr)]
    simp [N1, N0, Finsupp.update_apply, ar_eq_ar, hpl]
  · rw [ht2.outside _ (literalWrites_off_register _ _ _ hlen)]
    simp [N1]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
