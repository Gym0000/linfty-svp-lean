import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract

/-! # Memory and code layout of the bounded multiword Euclidean controller -/

set_option linter.unusedSimpArgs false

noncomputable section

namespace FasterSVP.GDD26.Lib.Lcm.GCD

open WordRAM WordRAM.Compose Binary Binary.Machine

structure Ready (L a b : ℕ) (M : Memory) : Prop where
  positive : 0 < L
  alen : a.bits.length ≤ L
  blen : b.bits.length ≤ L
  one : M oneReg = 1
  two : M (ar 6) = 2
  width : M (ar 44) = L
  an : M (ar 45) = a.bits.length
  bn : M (ar 46) = b.bits.length
  ap : M (ar 47) = 2 * L
  bp : M (ar 48) = 4 * L
  rp : M (ar 49) = 3 * L
  qp : M (ar 50) = 2 * L
  zp : M (ar 51) = 10 * L
  zero : M (ar 52) = 0
  as : DigitsAt 1 a.bits (2 * L) M
  bs : DigitsAt 1 b.bits (4 * L) M
  zs : DigitsAt 1 (List.replicate (2 * L) false) (10 * L) M

theorem codeAt_prefix {C : Program} {base : ℕ} {pre post : Program}
    (hc : CallCodeAt C base (pre ++ post)) : CallCodeAt C base pre := by
  intro i hi
  simpa only [List.getElem?_append_left hi] using hc i (by simp; omega)

theorem codeAt_tail {C : Program} {base : ℕ} {pre post : Program}
    (hc : CallCodeAt C base (pre ++ post)) : CallCodeAt C (base + pre.length) post := by
  intro i hi
  simpa only [List.getElem?_append_right (by omega : pre.length ≤ pre.length + i),
    Nat.add_sub_cancel_left, Nat.add_assoc] using hc (pre.length + i) (by simp; omega)

end FasterSVP.GDD26.Lib.Lcm.GCD
