import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileTrace

/-! Loop certificates separate one test/body round from finite iteration. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile.Block
open Compose FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.Lib.Lcm.GCD

theorem loop_test_codeAt {C : Program} {p q r : ℕ} {test body : Block}
    (hc : CallCodeAt C p ((loop test body r).code p q)) :
    CallCodeAt C p (test.code p (p + test.length)) := by
  simp only [loop, List.append_assoc] at hc
  exact codeAt_prefix hc

theorem loop_guard_codeAt {C : Program} {p q r : ℕ} {test body : Block}
    (hc : CallCodeAt C p ((loop test body r).code p q)) :
    CallCodeAt C (p + test.length)
      [.jnz r (p + test.length + 2), .jnz oneReg q] := by
  simp only [loop, List.append_assoc] at hc
  have ht := codeAt_tail hc
  rw [test.sized] at ht
  exact codeAt_prefix ht

theorem loop_body_codeAt {C : Program} {p q r : ℕ} {test body : Block}
    (hc : CallCodeAt C p ((loop test body r).code p q)) :
    CallCodeAt C (p + test.length + 2) (body.code (p + test.length + 2) p) := by
  simpa only [loop, List.length_append, test.sized, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.add_assoc] using codeAt_tail hc

theorem loop_stop_trace {w p q r B nt : ℕ} {C : Program} {W : Finset ℕ}
    {M R : Memory} {test body : Block}
    (hc : CallCodeAt C p ((loop test body r).code p q))
    (ht : Trace w C B W p M nt (p + test.length) R)
    (hr : R r = 0) (ho : R oneReg = 1) (hm : usedCells R ≤ B) :
    Trace w C B W p M (nt + 2) q R := by
  have hg := loop_guard_codeAt hc
  have h0 := hg 0 (by simp)
  have h1 := hg 1 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
  exact ht.trans (.cons (.jnz r (p + test.length + 2)) h0 (by simp [Ordinary])
    (by simp [Instr.exec, hr]) hm (outside_refl _ _)
    (.cons (.jnz oneReg q) h1 (by simp [Ordinary]) (by simp [Instr.exec, ho]) hm
      (outside_refl _ _) (.nil _ _)))

theorem loop_round_trace {w p q r B nt nb : ℕ} {C : Program} {W : Finset ℕ}
    {M R S : Memory} {test body : Block}
    (hc : CallCodeAt C p ((loop test body r).code p q))
    (ht : Trace w C B W p M nt (p + test.length) R)
    (hr : R r ≠ 0) (hm : usedCells R ≤ B)
    (hb : Trace w C B W (p + test.length + 2) R nb p S) :
    Trace w C B W p M (nt + (nb + 1)) p S := by
  have h0 := loop_guard_codeAt hc 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
  exact ht.trans (.cons (.jnz r (p + test.length + 2)) h0 (by simp [Ordinary])
    (by simp [Instr.exec, hr]) hm (outside_refl _ _) hb)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile.Block
