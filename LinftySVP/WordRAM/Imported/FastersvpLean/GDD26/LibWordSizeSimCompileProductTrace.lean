import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductRows
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSliceNonempty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDigitStep
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeEmpty
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithFinish

/-! Allocation, the general row/column loop, and canonical product digits. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem product_trace (w p q B vp vq f : ℕ) (C : Program)
    (hc : CallCodeAt C p ((product 0 1 2).code p q)) (xs ys : List Bool) (M : Memory)
    (hp : M (ar (ptr 0)) = vp) (hn : M (ar (len 0)) = xs.length) (hd : DigitsAt 1 xs vp M)
    (hqp : M (ar (ptr 1)) = vq) (hqn : M (ar (len 1)) = ys.length) (hqd : DigitsAt 1 ys vq M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : M (ar 112) = f) (h2 : M (ar 137) = 2) (ho : M oneReg = 1)
    (hw : f + (xs.length + ys.length + 1) < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (ha : 3 * (f + (xs.length + ys.length + 1)) ≤ B) :
    let n := xs.length + ys.length + 1
    let zs := (bitsToNat xs * bitsToNat ys).bits
    ∃ nt N, nt ≤ 128 * n ^ 2 + 128 ∧ Trace w C B (arithFrame f n) p M nt q N ∧
      N (ar (ptr 2)) = f ∧ N (ar (len 2)) = zs.length ∧ N (ar 112) = f + n ∧
      DigitsAt 1 zs f N ∧ zs.length ≤ n := by
  let n := xs.length + ys.length + 1
  have hc' : CallCodeAt C p ((productSetup ⋙ productRows ⋙ normalize 2).code p q) := by
    simpa only [product, productSetup, productRows, productRow, productColumns, productColumn,
      productMath, productRowFinish, Block.seq, List.append_assoc, Nat.add_assoc] using hc
  obtain ⟨R, ht0, hRp, hRn, hRf, hRi, hRd⟩ := product_setup_trace w p _ B f xs.length ys.length C
    (Block.codeAt_left hc') M hn hqn hf ho hw hm hB ha
  have hRreg (j : ℕ) (hj : j ≠ 112 ∧ j ≠ ptr 2 ∧ j ≠ len 2 ∧ j < 300) : R (ar j) = M (ar j) :=
    ht0.outside _ (arithFrame_off_register hj)
  have hRdata : ProductData xs ys vp vq f R := by
    refine ⟨(hRreg _ (by decide)).trans hp, (hRreg _ (by decide)).trans hn, ?_,
      (hRreg _ (by decide)).trans hqp, (hRreg _ (by decide)).trans hqn, ?_, hRp,
      (ht0.outside _ (arithFrame_off_one _ _)).trans ho, (hRreg _ (by decide)).trans h2⟩
    · intro i hi; rw [ht0.outside _ (arithFrame_off_below (by omega))]; exact hd i hi
    · intro i hi; rw [ht0.outside _ (arithFrame_off_below (by omega))]; exact hqd i hi
  have hzero (m : ℕ) : bitsToNat (List.replicate m false) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, bitsToNat, ih]
  have hc1 := Block.codeAt_right (a := productSetup) hc'
  obtain ⟨nl, S, us, hnl, ht1, hus, hSd, hval⟩ := product_rows_trace w _ _ B vp vq f n C
    (Block.codeAt_left hc1) xs ys hx hy (by dsimp [n]; omega) hw hw4 hB ha xs.length 0 R
      (List.replicate n false) (by omega) hRdata (by simp) hRi hRd
      (by simp [hzero, bitsToNat]) (by intro k hk hh; simp) (ht0.bound hm)
  have ht1' := ht1.weaken (productRowFrame_sub f n)
  have hSp : S (ar (ptr 2)) = f := (ht1.outside _ (productRowFrame_off_register (by decide))).trans hRp
  have hSn : S (ar (len 2)) = n := (ht1.outside _ (productRowFrame_off_register (by decide))).trans hRn
  have hSf : S (ar 112) = f + n := (ht1.outside _ (productRowFrame_off_register (by decide))).trans hRf
  have hSo : S oneReg = 1 := (ht1'.outside _ (arithFrame_off_one _ _)).trans hRdata.one
  obtain ⟨nn, N, hnn, ht2, hNn⟩ := normalize_trace w _ q B 2 f C (Block.codeAt_right (a := productRows) hc1)
    us S (by decide) hSp (by rw [hus]; exact hSn) hSd hSo (by rw [hus]; exact hw)
    (ht1.bound (ht0.bound hm)) (digitScratch_bound hB (by omega))
  have he : normalizeDigits us = (bitsToNat xs * bitsToNat ys).bits := by rw [normalizeDigits_eq_bits, hval]
  have hlen : (bitsToNat xs * bitsToNat ys).bits.length ≤ n := by
    rw [← he]; exact (normalizeDigits_length _).trans hus.le
  refine ⟨9 * n + 20 + nl + nn, N, ?_, (ht0.trans ht1').trans (ht2.weaken (normalizeFrame_sub_arith f n)),
    (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSp, by simpa only [he] using hNn,
    (ht2.outside _ (normalizeFrame_off_register (by decide))).trans hSf, ?_, hlen⟩
  · have hxN : xs.length ≤ n := by dsimp [n]; omega
    have hyN : ys.length ≤ n := by dsimp [n]; omega
    have hnN : n ≤ n ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) n
    rw [hus] at hnn
    change 9 * n + 20 + nl + nn ≤ 128 * n ^ 2 + 128
    nlinarith only [hnl, hnn, (by simpa [pow_two] using Nat.mul_le_mul hyN hxN), hnN, hxN]
  · rw [← he]
    intro i hi
    rw [ht2.outside _ (normalizeFrame_off_lane _ _ _ (by decide))]
    exact digits_normalize hSd i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
