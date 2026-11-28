import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileDecodeLoop
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileReadPair

/-! Decode exactly those native lengths whose full value is known to fit. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem decode_trace (w p q B slot r vp : ℕ) (C : Program)
    (hc : CallCodeAt C p ((decode slot r).code p q)) (xs : List Bool) (M : Memory)
    (hslot : slot < 50) (hr : 344 < r) (hp : M (ar (ptr slot)) = vp)
    (hn : M (ar (len slot)) = xs.length) (hd : DigitsAt 1 xs vp M) (ho : M oneReg = 1)
    (hw : vp + xs.length < 2 ^ w) (hval : bitsToNat xs < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (hrB : ar r < B) :
    ∃ N, Trace w C B (decodeFrame r) p M (13 * xs.length + 8) q N ∧ N (ar r) = bitsToNat xs := by
  let setup : Program := [.const (ar r) 0, .load (ar 310) (ar 310) 0 (ar (len slot))]
  have hdet : setup.Deterministic := by simp [setup, Program.Deterministic]
  have hcSetup : CallCodeAt C p ((atomicSeq setup hdet).code p (p + 4)) := Block.codeAt_pair hc
  have ht0 := atomicSeq_trace w p (p + 4) B C setup hdet (by simp [setup]) hcSetup (decodeFrame r)
    (by intro i hi; simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp [Direct, decodeFrame]) (decodeFrame_off_one r)
    (by intro a ha; simp only [decodeFrame, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hrB
        all_goals exact digitScratch_bound hB (by omega)) M hm ho
  let R := directMemory w M setup
  have hidx : len slot < 300 := by dsimp [len]; omega
  have hRi : R (ar 310) = xs.length := by
    simpa [R, setup, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar,
      show len slot ≠ r by omega] using hn
  have hRv : R (ar r) = bitsToNat (xs.drop xs.length) := by
    simp [R, setup, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar,
      show r ≠ 310 by omega, bitsToNat]
  have hRp : R (ar (ptr slot)) = vp := (ht0.outside _ (decodeFrame_off_register (by
    have : ptr slot < 300 := by dsimp [ptr]; omega
    omega))).trans hp
  have hRd : DigitsAt 1 xs vp R := by
    intro i hi; rw [ht0.outside _ (decodeFrame_off_lane _ _ _ (by decide))]; exact hd i hi
  have hcLoop : CallCodeAt C (p + 4) ((loop (mov 313 310) (decodeBody slot r) (ar 313)).code (p + 4) q) :=
    Block.codeAt_right (Block.codeAt_right (a := set r 0) hc)
  obtain ⟨N, ht1, hNv⟩ := decode_loop_trace w (p + 4) q B slot r vp C hcLoop xs hslot hr hw hval hB hrB
    xs.length R le_rfl hRp hRd ((ht0.outside _ (decodeFrame_off_one r)).trans ho) hRi hRv (ht0.bound hm)
  refine ⟨N, ?_, hNv⟩
  convert ht0.trans ht1 using 1 <;> simp only [setup, List.length_cons, List.length_nil] <;> omega

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
