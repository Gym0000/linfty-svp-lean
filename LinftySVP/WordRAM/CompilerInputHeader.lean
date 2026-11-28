import LinftySVP.WordRAM.CompilerInputInit
import LinftySVP.WordRAM.CompilerConstant

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

theorem nativeFrame_bound (n B : ℕ) (hB : ar 751 < B) (ha : 3 * (3 + n) ≤ B) :
    nativeFrame 0 3 n ⊆ Finset.range B := by
  intro a h
  simp only [nativeFrame, literalFrame, literalWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · rcases h with rfl | rfl <;> dsimp [ar, laneAddr] at * <;> exact Finset.mem_range.mpr (by omega)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hi' := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by dsimp [laneAddr]; omega)
  · rcases h with rfl | rfl <;> exact Finset.mem_range.mpr (by dsimp [ar, laneAddr, ptr, len] at *; omega)
  · rcases h with rfl | rfl <;> exact Finset.mem_range.mpr (by dsimp [ar, laneAddr] at *; omega)

theorem native_frame (n : ℕ) (m out : Machine.Memory)
    (hf : Outside (nativeFrame 0 3 n) m out) : Memory.Frame 3 m out := by
  constructor
  · intro i
    apply hf
    simp only [nativeFrame, literalFrame, literalWrites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨⟨⟨(ar_ne_lane _ 0 i (by decide)).symm,
      (ar_ne_lane _ 0 i (by decide)).symm⟩, ?_⟩,
      (ar_ne_lane _ 0 i (by decide)).symm, (ar_ne_lane _ 0 i (by decide)).symm⟩,
      (ar_ne_lane _ 0 i (by decide)).symm, (ar_ne_lane _ 0 i (by decide)).symm⟩
    rintro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    dsimp [laneAddr] at he
    omega
  · intro i hi
    exact hf _ (nativeFrame_off_below hi)

theorem written_native (i r : ℕ) (m : Machine.Memory) :
    Memory.written tableBase i 0 1 m (ar r) = m (ar r) := by
  apply Memory.written_outside
  rintro h
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
  exact Memory.address_ne_ar _ _ _ _ he

theorem written_one (i : ℕ) (m : Machine.Memory) :
    Memory.written tableBase i 0 1 m oneReg = m oneReg := by
  apply Memory.written_outside
  rintro h
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
  dsimp [Memory.address, oneReg, laneAddr] at he
  omega

theorem header_trace (x : List Bool) (cells w B p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (header.code p q)) (m : Machine.Memory)
    (h : Stage x cells 0 m) (hxc : x.length < cells)
    (hm : usedCells m ≤ B) (hB : ar 751 < B)
    (hcap : 3 * (tableBase + 4 * cells) ≤ B)
    (ha : 3 * (3 + x.length.bits.length) ≤ B)
    (hw : 3 + x.length.bits.length < 2 ^ w) :
    ∃ out, Trace w C B (Finset.range B) p m (12 * x.length.bits.length + 19) q out ∧
      MemoryInvariant cells (Algorithm.loadBits x) out ∧
      out (ar 112) = 3 + x.length.bits.length ∧ out (ar sourcePC) = 0 := by
  let m0 := m.update (ar pointer) x.length
  have hptr : ar pointer < B := by dsimp [ar, pointer, laneAddr] at *; omega
  have ht0 := raw_single_trace w p (p + 2) B C
    (.load (ar pointer) (ar pointer) 0 0) (by simp [Program.Deterministic])
    (Block.codeAt_left hc) ({ar pointer} : Finset ℕ) m m0 (by simp [Ordinary])
    (by simp [Instr.exec, m0]; exact congrArg (m.update (ar pointer)) (by simpa [laneAddr] using h.header))
    (usedCells_update_le _ _ _ _ hm hptr) (outside_update _ _ _ _ (by simp))
    (by simp [m0, Finsupp.update_apply, one_ne_ar, h.one])
  have h0o : m0 oneReg = 1 := by simp [m0, Finsupp.update_apply, one_ne_ar, h.one]
  have h0f : m0 (ar 112) = 3 := by simp [m0, Finsupp.update_apply, ar_eq_ar, pointer, h.frontier]
  have h02 : m0 (ar 137) = 2 := by simp [m0, Finsupp.update_apply, ar_eq_ar, pointer, h.two]
  obtain ⟨N, htn, hnp, hnl, hnf, hnd⟩ := number_trace w (p + 2) _ B 0 pointer 3 x.length C
    (Block.codeAt_left (Block.codeAt_right hc)) m0 (by decide) (by decide) h0f
    (by simp [m0]) h02 h0o hw (by omega) (ht0.bound hm)
    (by dsimp [ar, laneAddr] at *; omega) ha
  have hno : N oneReg = 1 := (htn.outside _ (nativeFrame_off_one _ _ _)).trans h0o
  let S := N.update (ar pointer) 0
  have hts := set_trace w _ _ B pointer 0 C
    (Block.codeAt_left (Block.codeAt_right (Block.codeAt_right hc)))
    ({ar pointer} : Finset ℕ) N (by simp) hptr (htn.bound (ht0.bound hm)) hno (by positivity)
  have hso : S oneReg = 1 := by simp [S, Finsupp.update_apply, one_ne_ar, hno]
  have hstore := Memory.store_trace tableBase pointer 0 1 0 cells w B _ q C
    (Block.codeAt_right (Block.codeAt_right (Block.codeAt_right hc))) S (by simp [S]) hso
    (by omega) hcap (hts.bound (htn.bound (ht0.bound hm)))
  let out := Memory.written tableBase 0 0 1 S
  have hpframe : Memory.Frame 3 m m0 := by
    constructor
    · intro a; simp [m0, Finsupp.update_apply, (ar_ne_lane pointer 0 a (by decide)).symm]
    · intro a hi; simp [m0, Finsupp.update_apply, (ar_ne_lane pointer 1 a (by decide)).symm]
  have hsframe : Memory.Frame 3 N S := by
    constructor
    · intro a; simp [S, Finsupp.update_apply, (ar_ne_lane pointer 0 a (by decide)).symm]
    · intro a hi; simp [S, Finsupp.update_apply, (ar_ne_lane pointer 1 a (by decide)).symm]
  have hframe := (hpframe.trans (native_frame x.length.bits.length m0 N htn.outside)).trans hsframe
  have hneg (j : ℕ) (hj : j = ptr 1 ∨ j = len 1) : S (ar j) = 0 := by
    have hjp : j ≠ pointer := by rcases hj with rfl | rfl <;> decide
    simp only [S, Finsupp.update_apply, ar_eq_ar, hjp, ↓reduceIte]
    rw [htn.outside _ (nativeFrame_off_register (j := j) (s := 0) (by
      rcases hj with rfl | rfl <;> decide))]
    simp only [m0, Finsupp.update_apply, ar_eq_ar, hjp, ↓reduceIte]
    rcases hj with rfl | rfl
    · exact h.negativePointer
    · exact h.negativeLength
  have hSp : S (ar (ptr 0)) = 3 := by simpa [S, Finsupp.update_apply, ar_eq_ar, pointer, ptr] using hnp
  have hSl : S (ar (len 0)) = x.length.bits.length := by
    simpa [S, Finsupp.update_apply, ar_eq_ar, pointer, len] using hnl
  have hSd : DigitsAt 1 x.length.bits 3 S := by
    intro i hi
    simpa [S, Finsupp.update_apply, (ar_ne_lane pointer 1 _ (by decide)).symm] using hnd i hi
  have hSf : S (ar 112) = 3 + x.length.bits.length := by
    simpa [S, Finsupp.update_apply, ar_eq_ar, pointer] using hnf
  have hdescriptor : Memory.Descriptor tableBase 0 (Signed.Pair.encode (x.length : ℤ))
      (3 + x.length.bits.length) out := by
    apply Memory.written_descriptor
    · constructor
      · exact ⟨3, hSp, by simpa [Signed.Pair.encode] using hSl, by simpa [Signed.Pair.encode] using hSd⟩
      · exact ⟨0, hneg _ (Or.inl rfl), by simpa [Signed.Pair.encode] using hneg _ (Or.inr rfl),
          by simp [DigitsAt, Signed.Pair.encode]⟩
    · simpa [hSp, Signed.Pair.encode]
    · simp [hneg _ (Or.inl rfl), Signed.Pair.encode]
  have htable : Memory.Represents tableBase cells (3 + x.length.bits.length)
      (Algorithm.loadBits x) out := by
    constructor
    · intro a hac
      by_cases he : a = 0
      · subst a; simpa only [Algorithm.loadBits_header] using hdescriptor
      · exact Memory.written_preserves_descriptor he ((h.done a (by omega) hac).frame hframe (by omega))
    · intro a ha
      exact loadBits_zero x a (by omega)
  have hW : ({ar pointer} : Finset ℕ) ⊆ Finset.range B := by simpa using hptr
  have hT : Memory.tableCells tableBase 0 ⊆ Finset.range B := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr ((Memory.address_lt (by omega : 0 < cells) (Finset.mem_range.mp hj)).trans_le hcap)
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · convert (((ht0.weaken hW).trans (htn.weaken (nativeFrame_bound _ B hB ha))).trans
      (hts.weaken hW)).trans (hstore.weaken hT) using 1 <;> omega
  · refine ⟨?_, by rw [written_one]; exact hso, ?_, ?_, ?_, ?_⟩
    · change Memory.Represents _ _ (out (ar 112)) _ _
      rw [written_native, hSf]
      exact htable
    · rw [written_native]
      rw [show S (ar 137) = N (ar 137) by simp [S, Finsupp.update_apply, ar_eq_ar, pointer]]
      rw [htn.outside _ (nativeFrame_off_register (j := 137) (s := 0) (by decide))]
      exact h02
    · rw [Memory.written_digits, hframe.2 0 (by decide)]
      exact h.digits.1
    · rw [written_native, hSf]; omega
    · intro j hj
      rw [written_native]
      rw [show S (ar j) = N (ar j) by simp [S, Finsupp.update_apply, ar_eq_ar, show j ≠ pointer by dsimp [pointer]; omega]]
      rw [htn.outside _ (nativeFrame_off_register (j := j) (s := 0) (by dsimp [ptr, len]; omega))]
      simpa [m0, Finsupp.update_apply, ar_eq_ar, show j ≠ pointer by dsimp [pointer]; omega] using h.high j hj
  · exact (written_native _ _ _).trans hSf
  · rw [written_native]
    rw [show S (ar sourcePC) = N (ar sourcePC) by simp [S, Finsupp.update_apply, ar_eq_ar, pointer, sourcePC]]
    rw [htn.outside _ (nativeFrame_off_register (j := sourcePC) (s := 0) (by decide))]
    simpa [m0, Finsupp.update_apply, ar_eq_ar, pointer, sourcePC] using h.sourcePC

end LinftySVP.WordRAM.Compiler.Input
