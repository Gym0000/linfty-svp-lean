import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAtomic

/-! High-to-low native decoding, with a bound for every partial accumulator. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem decode_value_step (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    2 * bitsToNat (xs.drop (i + 1)) + digit xs[i] = bitsToNat (xs.drop i) := by
  conv_rhs => rw [List.drop_eq_getElem_cons hi]
  simp only [bitsToNat, digit]
  omega

theorem decode_value_bound (xs : List Bool) (i : ℕ) : bitsToNat (xs.drop i) ≤ bitsToNat xs := by
  rw [Sim.drop_value]
  exact Nat.div_le_self _ _

def decodeFrame (r : ℕ) : Finset ℕ := {ar r, ar 303, ar 305, ar 310, ar 313}
def decodeBody (slot r : ℕ) : Block :=
  dec 310 ⋙ add 303 (ptr slot) 310 ⋙ load 305 303 1 ⋙ add r r r ⋙ add r r 305

theorem decodeFrame_off_register {r j : ℕ}
    (hj : j ≠ r ∧ j ≠ 303 ∧ j ≠ 305 ∧ j ≠ 310 ∧ j ≠ 313) : ar j ∉ decodeFrame r := by
  simpa [decodeFrame, ar_eq_ar] using hj
theorem decodeFrame_off_one (r : ℕ) : oneReg ∉ decodeFrame r := by simp [decodeFrame, one_ne_ar]
theorem decodeFrame_off_lane (r lane i : ℕ) (hl : lane < 2) : laneAddr lane i ∉ decodeFrame r := by
  simp [decodeFrame, (ar_ne_lane _ lane i hl).symm]

theorem decode_body_trace (w p q B slot r vp i : ℕ) (C : Program)
    (hc : CallCodeAt C p ((decodeBody slot r).code p q)) (xs : List Bool) (M : Memory)
    (hslot : slot < 50) (hr : 344 < r) (hi : i < xs.length)
    (hp : M (ar (ptr slot)) = vp) (hn : M (ar 310) = i + 1)
    (hv : M (ar r) = bitsToNat (xs.drop (i + 1))) (hd : DigitsAt 1 xs vp M)
    (ho : M oneReg = 1) (hw : vp + xs.length < 2 ^ w) (hval : bitsToNat xs < 2 ^ w)
    (hm : usedCells M ≤ B) (hB : ar 344 < B) (hrB : ar r < B) :
    ∃ N, Trace w C B (decodeFrame r) p M 10 q N ∧
      N (ar 310) = i ∧ N (ar r) = bitsToNat (xs.drop i) := by
  let is : Program := [.sub (ar 310) (ar 310) oneReg,
    .add (ar 303) (ar (ptr slot)) (ar 310), .load (ar 305) (ar 303) 3 1,
    .add (ar r) (ar r) (ar r), .add (ar r) (ar r) (ar 305)]
  have hdet : is.Deterministic := by simp [is, Program.Deterministic]
  have hc' : CallCodeAt C p ((atomicSeq is hdet).code p q) := hc
  have ht := atomicSeq_trace w p q B C is hdet (by simp [is]) hc' (decodeFrame r) (by
    intro z hz
    simp only [is, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [Direct, decodeFrame])
    (decodeFrame_off_one r) (by
      intro a ha
      simp only [decodeFrame, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact hrB
      all_goals exact digitScratch_bound hB (by omega)) M hm ho
  have hstep := decode_value_step xs i hi
  have hbound := (decode_value_bound xs i).trans_lt hval
  have hdouble : 2 * bitsToNat (xs.drop (i + 1)) < 2 ^ w := by omega
  have haddr : vp + i < 2 ^ w := by omega
  have hidx : ptr slot < 300 := by dsimp [ptr]; omega
  have hnr : r ≠ 310 ∧ r ≠ 303 ∧ r ≠ 305 := by omega
  let N := directMemory w M is
  refine ⟨N, ht, ?_, ?_⟩
  · simp [N, is, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar,
      one_ne_ar, hn, ho, Nat.add_sub_cancel, hnr, Ne.symm hnr.1, Ne.symm hnr.2.1,
      Ne.symm hnr.2.2]
  · have hdigit := hd i hi
    change M (3 * (vp + i) + 1) = digit xs[i] at hdigit
    have hne : ptr slot ≠ 310 ∧ ptr slot ≠ 303 ∧ ptr slot ≠ 305 ∧ ptr slot ≠ r := by omega
    simp only [N, is, directMemory, Instr.exec, Finsupp.update_apply, ar_eq_ar,
      one_ne_ar, Nat.reduceEqDiff, hne, Ne.symm hne.1, hnr, Ne.symm hnr.1,
      Ne.symm hnr.2.1, Ne.symm hnr.2.2,
      Nat.zero_add, Nat.mul_one, hp, hn, ho, Nat.add_sub_cancel, ↓reduceIte,
      Nat.mod_eq_of_lt haddr,
      show 3 * (vp + i) + 1 ≠ ar 303 from (ar_ne_lane _ 1 _ (by decide)).symm,
      show 3 * (vp + i) + 1 ≠ ar 310 from (ar_ne_lane _ 1 _ (by decide)).symm, hdigit, hv]
    rw [show bitsToNat (xs.drop (i + 1)) + bitsToNat (xs.drop (i + 1)) =
      2 * bitsToNat (xs.drop (i + 1)) by omega, Nat.mod_eq_of_lt hdouble,
      hstep, Nat.mod_eq_of_lt hbound]

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
