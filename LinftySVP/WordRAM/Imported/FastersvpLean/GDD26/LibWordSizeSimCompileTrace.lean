import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileExec
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticDenLcmAssemblyStraight

/-! Compositional physical traces for the compiler's actual control blocks.
These certificates count continuation jumps and bound every intermediate write. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine

namespace Block

theorem jump_trace (w p q target B : ℕ) (C : Program)
    (hc : CallCodeAt C p ((jump target).code p q)) (W : Finset ℕ)
    (M : Memory) (ho : M oneReg = 1) (hm : usedCells M ≤ B) :
    Trace w C B W p M 1 target M := by
  have hi := hc 0 (by simp only [jump, List.length_cons, List.length_nil]; omega)
  simp only [Nat.add_zero, jump_get] at hi
  exact .cons (.jnz oneReg target) hi (by simp [Ordinary])
    (by simp [Instr.exec, ho]) hm (outside_refl _ _) (.nil _ _)

/-- A raw direct prefix pays for its final continuation jump as well. -/
theorem raw_trace (is : Program) (hi : is.Deterministic) (w p q B : ℕ)
    (C : Program) (hc : CallCodeAt C p ((raw is hi).code p q))
    (W : Finset ℕ) (hd : ∀ i ∈ is, Direct W i)
    (hb : ∀ a ∈ W, a < B) (M : Memory) (hm : usedCells M ≤ B)
    (ho : directMemory w M is oneReg = 1) :
    Trace w C B W p M (is.length + 1) q (directMemory w M is) := by
  have ht := straight_trace w p B C is W
    (FasterSVP.GDD26.Lib.Lcm.GCD.codeAt_prefix hc) hd hb M hm
  have hj : CallCodeAt C (p + is.length) ((jump q).code (p + is.length) q) :=
    FasterSVP.GDD26.Lib.Lcm.GCD.codeAt_tail hc
  exact ht.trans (jump_trace w _ q q B C hj W _ ho (ht.bound hm))

theorem branch_yes_codeAt {C : Program} {p q r : ℕ} {yes no : Block}
    (hc : CallCodeAt C p ((branch r yes no).code p q)) :
    CallCodeAt C (p + 2) (yes.code (p + 2) q) := by
  have hc' := hc
  simp only [branch, List.append_assoc] at hc'
  exact FasterSVP.GDD26.Lib.Lcm.GCD.codeAt_prefix
    (FasterSVP.GDD26.Lib.Lcm.GCD.codeAt_tail hc')

theorem branch_no_codeAt {C : Program} {p q r : ℕ} {yes no : Block}
    (hc : CallCodeAt C p ((branch r yes no).code p q)) :
    CallCodeAt C (p + 2 + yes.length) (no.code (p + 2 + yes.length) q) := by
  simpa only [branch, List.length_append, List.length_cons, List.length_nil,
    yes.sized, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd] using
    FasterSVP.GDD26.Lib.Lcm.GCD.codeAt_tail
      hc

@[simp] theorem branch_get_zero (p q r : ℕ) (yes no : Block) :
    ((branch r yes no).code p q)[0]? = some (.jnz r (p + 2)) := rfl

@[simp] theorem branch_get_one (p q r : ℕ) (yes no : Block) :
    ((branch r yes no).code p q)[1]? =
      some (.jnz oneReg (p + 2 + yes.length)) := rfl

/-- Taking the true arm consumes one test instruction. -/
theorem branch_yes_trace {w p q r B n target : ℕ} {C : Program}
    {W : Finset ℕ} {M N : Memory} {yes no : Block}
    (hc : CallCodeAt C p ((branch r yes no).code p q))
    (hr : M r ≠ 0) (hm : usedCells M ≤ B)
    (ht : Trace w C B W (p + 2) M n target N) :
    Trace w C B W p M (n + 1) target N := by
  have hi := hc 0 (by simp only [branch, List.length_append,
    List.length_cons, List.length_nil, yes.sized, no.sized]; omega)
  simp only [Nat.add_zero, branch_get_zero] at hi
  exact .cons (.jnz r (p + 2)) hi (by simp [Ordinary])
    (by simp [Instr.exec, hr]) hm (outside_refl _ _) ht

/-- Taking the false arm consumes the test and the skip jump. -/
theorem branch_no_trace {w p q r B n target : ℕ} {C : Program}
    {W : Finset ℕ} {M N : Memory} {yes no : Block}
    (hc : CallCodeAt C p ((branch r yes no).code p q))
    (hr : M r = 0) (ho : M oneReg = 1) (hm : usedCells M ≤ B)
    (ht : Trace w C B W (p + 2 + yes.length) M n target N) :
    Trace w C B W p M (n + 2) target N := by
  have hlen : 2 ≤ ((branch r yes no).code p q).length := by
    rw [(branch r yes no).sized]; change 2 ≤ 2 + yes.length + no.length; omega
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  simp only [Nat.add_zero, branch_get_zero, branch_get_one] at h0 h1
  exact .cons (.jnz r (p + 2)) h0 (by simp [Ordinary])
    (by simp [Instr.exec, hr]) hm (outside_refl _ _)
    (.cons (.jnz oneReg (p + 2 + yes.length)) h1 (by simp [Ordinary])
      (by simp [Instr.exec, ho]) hm (outside_refl _ _) ht)

end Block

/-- Trace transfer with the old peak retained, even if old temporary storage
has already been cleared before the start of this block. -/
theorem trace_run_peak {w B n p q : ℕ} {C : Program} {W : Finset ℕ} {M N : Memory}
    (h : Trace w C B W p M n q N) (O : Oracle) (s : State)
    (hpc : s.pc = p) (hh : s.halted = false) (hm : s.mem = M) :
    let t := (stepFn w O C)^[n] s
    t.pc = q ∧ t.halted = false ∧ t.mem = N ∧
      t.time = s.time + n ∧ t.peak ≤ max s.peak (w * B) := by
  induction h generalizing s with
  | nil => exact ⟨hpc, hh, hm, by simp, le_max_left _ _⟩
  | @cons p M q N r R n i hc ho he hb hf ht ih =>
      have hs := stepFn_of_ordinary w O C s i hh (by simpa only [hpc] using hc) ho
      rw [hpc, hm, he] at hs
      rw [Function.iterate_succ_apply, hs]
      obtain ⟨hp', hh', hm', ht', hs'⟩ := ih (s.advance w q N false) rfl rfl rfl
      refine ⟨hp', hh', hm', ?_, ?_⟩
      · simpa only [State.advance, Nat.add_assoc, Nat.add_comm 1 n] using ht'
      · apply hs'.trans
        simp only [State.advance, spaceBits, max_le_iff]
        exact ⟨⟨le_max_left _ _, (Nat.mul_le_mul_left w hb).trans (le_max_right _ _)⟩,
          le_max_right _ _⟩

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
