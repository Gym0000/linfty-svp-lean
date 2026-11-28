import LinftySVP.WordRAM.CompilerInput

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

theorem loadBits_zero (x : List Bool) (a : ℕ) (ha : x.length < a) :
    Algorithm.loadBits x a = 0 := by
  classical
  simp only [Algorithm.loadBits, Finsupp.add_apply, Finset.sum_apply']
  rw [Finsupp.single_eq_of_ne (by omega : a ≠ 0), zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  exact Finsupp.single_eq_of_ne (by have h := j.isLt; omega)

theorem loadBits_tag (x : List Bool) (a : ℕ) (ha : 0 < a) (hn : a ≤ x.length) :
    Algorithm.loadBits x a = (loadInput x a + 1 : ℕ) := by
  have hj : a - 1 < x.length := by omega
  have hs := Algorithm.loadBits_bit x ⟨a - 1, hj⟩
  have ht := loadInput_bit x (a - 1) hj
  have he : 1 + (a - 1) = a := by omega
  rw [he] at hs ht
  change Algorithm.loadBits x a = (if x[a - 1] then 2 else 1) at hs
  rw [hs, ht]
  split <;> norm_num

structure Stage (x : List Bool) (cells remaining : ℕ) (m : Machine.Memory) : Prop where
  counter : m (ar pointer) = remaining
  one : m oneReg = 1
  two : m (ar 137) = 2
  frontier : m (ar 112) = 3
  digits : m (laneAddr 1 0) = 1 ∧ m (laneAddr 1 1) = 0 ∧ m (laneAddr 1 2) = 1
  header : m (laneAddr 0 0) = x.length
  unread : ∀ a, 0 < a → a ≤ remaining → m (laneAddr 0 a) = loadInput x a
  done : ∀ a, remaining < a → a < cells →
    Memory.Descriptor tableBase a (Signed.Pair.encode (Algorithm.loadBits x a)) 3 m
  negativePointer : m (ar (ptr 1)) = 0
  negativeLength : m (ar (len 1)) = 0
  sourcePC : m (ar Compiler.sourcePC) = 0
  high : ∀ j, 752 ≤ j → m (ar j) = 0

theorem bitOut_stage (x : List Bool) (cells i w : ℕ) (m : Machine.Memory)
    (h : Stage x cells (i + 1) m) (hn : i + 1 ≤ x.length)
    (hd : Memory.Descriptor tableBase (i + 1)
      (Signed.Pair.encode (loadInput x (i + 1) + 1 : ℕ)) 3 (bitOut w (i + 1) m)) :
    Stage x cells i (bitOut w (i + 1) m) := by
  have hreg (j : ℕ) (hj : j ≠ pointer ∧ j ≠ ptr 0 ∧ j ≠ len 0 ∧ j ≠ ptr 1 ∧ j ≠ len 1) :=
    bitOut_native w (i + 1) j m hj
  refine ⟨by simp [bitOut], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (bitOut_outside w (i + 1) m oneReg ?_).trans h.one
    simp only [Finset.mem_insert, Finset.mem_union, bitWrites, Finset.mem_singleton, not_or]
    refine ⟨one_ne_ar _, ⟨⟨one_ne_ar _, one_ne_ar _, one_ne_ar _, one_ne_ar _⟩, ?_⟩⟩
    rintro ha
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ha
    dsimp [Memory.address, oneReg, laneAddr] at he
    omega
  · rw [hreg 137 (by decide)]; exact h.two
  · rw [hreg 112 (by decide)]; exact h.frontier
  · simp only [bitOut_digit]; exact h.digits
  · rw [bitOut_low _ _ _ _ (by omega)]; exact h.header
  · intro a ha hi
    rw [bitOut_low _ _ _ _ (by omega)]
    exact h.unread a ha (by omega)
  · intro a ha hac
    by_cases he : a = i + 1
    · subst a
      rw [loadBits_tag x (i + 1) (by omega) hn]
      exact hd
    · exact bitOut_preserves_descriptor w (i + 1) a m _ he (h.done a (by omega) hac)
  · simp [bitOut, Memory.written, bitCode, directMemory, Instr.exec,
      Finsupp.update_apply, ar_eq_ar, ptr, len, pointer,
      fun a b c d => Ne.symm (Memory.address_ne_ar a b c d)]
  · simp [bitOut, Memory.written, bitCode, directMemory, Instr.exec,
      Finsupp.update_apply, ar_eq_ar, ptr, len, pointer,
      fun a b c d => Ne.symm (Memory.address_ne_ar a b c d)]
  · rw [hreg Compiler.sourcePC (by decide)]; exact h.sourcePC
  · intro j hj
    rw [hreg j (by dsimp [pointer, ptr, len]; omega)]
    exact h.high j hj

theorem bitsLoop_trace (x : List Bool) (cells n w B p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (bitsLoop.code p q))
    (hn : n ≤ x.length) (hxc : x.length < cells)
    (hB : ar 751 < B) (hcap : 3 * (tableBase + 4 * cells) ≤ B)
    (hw : 2 < 2 ^ w) :
    ∀ m, Stage x cells n m → usedCells m ≤ B →
    ∃ out, Trace w C B (writes cells) p m (14 * n + 3) q out ∧ Stage x cells 0 out := by
  induction n with
  | zero =>
    intro m h hm
    have ht := Block.raw_trace [] (by simp [Program.Deterministic]) w p (p + 1) B C
      (Block.loop_test_codeAt hc) (writes cells) (by simp)
      (by
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact (Finset.mem_range.mp ha).trans_le hcap
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          dsimp [ar, laneAddr] at *
          have hj' := Finset.mem_range.mp hj
          omega) m hm (by simpa [directMemory] using h.one)
    exact ⟨m, by simpa [directMemory] using
      Block.loop_stop_trace hc ht h.counter h.one hm, h⟩
  | succ n ih =>
    intro m h hm
    have hb := loadInput_positive_le_one x (n + 1) (by omega)
    obtain ⟨out, ht, hcounter, hd, hf, he⟩ := bitBody_trace w B (p + 3) p cells (n + 1)
      (loadInput x (n + 1)) C (Block.loop_body_codeAt hc) m h.counter
      (h.unread _ (by omega) le_rfl) h.one hm hB hcap (by omega) (by omega) hb h.digits
    have hs : Stage x cells n out := he ▸ bitOut_stage x cells n w m h hn (he ▸ hd)
    have htest := Block.raw_trace [] (by simp [Program.Deterministic]) w p (p + 1) B C
      (Block.loop_test_codeAt hc) (writes cells) (by simp)
      (by
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact (Finset.mem_range.mp ha).trans_le hcap
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          dsimp [ar, laneAddr] at *
          have hj' := Finset.mem_range.mp hj
          omega) m hm (by simpa [directMemory] using h.one)
    have hr := Block.loop_round_trace hc htest
      (by simpa [directMemory, h.counter] using (show n + 1 ≠ 0 by omega)) hm ht
    obtain ⟨finish, hfinish, hstage⟩ := ih (by omega) out hs (hr.bound hm)
    exact ⟨finish, by convert hr.trans hfinish using 1 <;>
      simp only [List.length_nil] <;> omega, hstage⟩

end LinftySVP.WordRAM.Compiler.Input
