import LinftySVP.WordRAM.CompilerInvariant

/-! # Loading the signed arithmetic environment from source-cell descriptors -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def PairBounded (positive negative : ℕ) (value : Signed.Pair) (frontier : ℕ) (m : Machine.Memory) : Prop :=
  Signed.PairAt positive negative value m ∧
    m (ar (ptr positive)) + value.positive.bits.length ≤ frontier ∧
    m (ar (ptr negative)) + value.negative.bits.length ≤ frontier

theorem loaded_pair_bounded (base cell positive negative frontier : ℕ)
    (m out : Machine.Memory) (value : Signed.Pair)
    (hd : Memory.Descriptor base cell value frontier m)
    (hl : Memory.Loaded base cell positive negative m out) :
    PairBounded positive negative value frontier out := by
  obtain ⟨⟨pp, hpp, hpn, hpd, hps⟩, ⟨np, hnp, hnn, hnd, hns⟩⟩ := hd
  refine ⟨⟨⟨pp, hl.1.trans hpp, hl.2.1.trans hpn, ?_⟩,
    ⟨np, hl.2.2.1.trans hnp, hl.2.2.2.1.trans hnn, ?_⟩⟩, ?_, ?_⟩
  · intro i hi
    rw [hl.2.2.2.2 _ (by simp [Memory.bank, Ne.symm (ar_ne_lane _ 1 _ (by decide))])]
    exact hpd i hi
  · intro i hi
    rw [hl.2.2.2.2 _ (by simp [Memory.bank, Ne.symm (ar_ne_lane _ 1 _ (by decide))])]
    exact hnd i hi
  · rw [hl.1, hpp]
    exact hps
  · rw [hl.2.2.1, hnp]
    exact hns

theorem PairBounded.frame_registers {positive negative frontier : ℕ} {value : Signed.Pair}
    {m out : Machine.Memory} (h : PairBounded positive negative value frontier m)
    (hframe : Memory.Frame frontier m out)
    (hp : out (ar (ptr positive)) = m (ar (ptr positive)))
    (hn : out (ar (len positive)) = m (ar (len positive)))
    (hmp : out (ar (ptr negative)) = m (ar (ptr negative)))
    (hmn : out (ar (len negative)) = m (ar (len negative))) :
    PairBounded positive negative value frontier out := by
  obtain ⟨⟨⟨pp, hpp, hpn, hpd⟩, ⟨np, hnp, hnn, hnd⟩⟩, hps, hns⟩ := h
  refine ⟨⟨⟨pp, hp.trans hpp, hn.trans hpn, ?_⟩,
    ⟨np, hmp.trans hnp, hmn.trans hnn, ?_⟩⟩, by rw [hp]; exact hps,
    by rw [hmp]; exact hns⟩
  · intro i hi
    rw [hframe.2 (pp + i) (by rw [hpp] at hps; omega)]
    exact hpd i hi
  · intro i hi
    rw [hframe.2 (np + i) (by rw [hnp] at hns; omega)]
    exact hnd i hi

theorem environment_four (op : Signed.Operation) (x y : ℤ) (frontier : ℕ) (m : Machine.Memory)
    (hx : PairBounded op.sourceBase (op.sourceBase + 1) (Signed.Pair.encode x) frontier m)
    (hy : PairBounded (op.sourceBase + 2) (op.sourceBase + 3) (Signed.Pair.encode y) frontier m)
    (hzero : ∀ i, 4 ≤ i → m (ar (ptr (op.sourceBase + i))) = 0 ∧
      m (ar (len (op.sourceBase + i))) = 0) :
    Environment op.sourceBase (operandEnv x y) frontier m := by
  intro i
  match i with
  | 0 =>
    obtain ⟨⟨⟨p, hp, hn, hd⟩, _⟩, hs, _⟩ := hx
    exact ⟨p, by simpa using hp, by simpa [operandEnv] using hn, hd, by rw [hp] at hs; exact hs⟩
  | 1 =>
    obtain ⟨⟨_, ⟨p, hp, hn, hd⟩⟩, _, hs⟩ := hx
    exact ⟨p, hp, hn, hd, by rw [hp] at hs; exact hs⟩
  | 2 =>
    obtain ⟨⟨⟨p, hp, hn, hd⟩, _⟩, hs, _⟩ := hy
    exact ⟨p, hp, hn, hd, by rw [hp] at hs; exact hs⟩
  | 3 =>
    obtain ⟨⟨_, ⟨p, hp, hn, hd⟩⟩, _, hs⟩ := hy
    exact ⟨p, hp, hn, hd, by rw [hp] at hs; exact hs⟩
  | i + 4 =>
    obtain ⟨hp, hn⟩ := hzero (i + 4) (by omega)
    exact ⟨0, hp, by simpa [operandEnv] using hn, by intro j hj; simp [operandEnv] at hj,
      by simp [operandEnv]⟩

theorem bank_preserves_other {positive negative positive' negative' : ℕ}
    {m out : Machine.Memory} (h : Outside (Memory.bank positive negative) m out)
    (hp : positive' ≠ positive ∧ positive' ≠ negative)
    (hn : negative' ≠ positive ∧ negative' ≠ negative) :
    out (ar (ptr positive')) = m (ar (ptr positive')) ∧
    out (ar (len positive')) = m (ar (len positive')) ∧
    out (ar (ptr negative')) = m (ar (ptr negative')) ∧
    out (ar (len negative')) = m (ar (len negative')) := by
  have hpl (a b : ℕ) : ptr a ≠ len b := by dsimp [ptr, len]; omega
  have hpp (a b : ℕ) (hab : a ≠ b) : ptr a ≠ ptr b := by dsimp [ptr]; omega
  have hll (a b : ℕ) (hab : a ≠ b) : len a ≠ len b := by dsimp [len]; omega
  repeat' constructor
  all_goals apply h
  all_goals simp only [Memory.bank, Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]
  · exact ⟨hpp _ _ hp.1, hpl _ _, hpp _ _ hp.2, hpl _ _⟩
  · exact ⟨Ne.symm (hpl _ _), hll _ _ hp.1, Ne.symm (hpl _ _), hll _ _ hp.2⟩
  · exact ⟨hpp _ _ hn.1, hpl _ _, hpp _ _ hn.2, hpl _ _⟩
  · exact ⟨Ne.symm (hpl _ _), hll _ _ hn.1, Ne.symm (hpl _ _), hll _ _ hn.2⟩

theorem bank_zero_tail (op : Signed.Operation) (positive negative : ℕ)
    (hslots : positive < op.sourceBase + 4 ∧ negative < op.sourceBase + 4)
    (m out : Machine.Memory)
    (hm : ∀ i, 4 ≤ i → m (ar (ptr (op.sourceBase + i))) = 0 ∧
      m (ar (len (op.sourceBase + i))) = 0)
    (hf : Outside (Memory.bank positive negative) m out) :
    ∀ i, 4 ≤ i → out (ar (ptr (op.sourceBase + i))) = 0 ∧
      out (ar (len (op.sourceBase + i))) = 0 := by
  intro i hi
  have hregs := bank_preserves_other hf
    (positive' := op.sourceBase + i) (negative' := op.sourceBase + i)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  exact ⟨hregs.1.trans (hm i hi).1, hregs.2.1.trans (hm i hi).2⟩

end LinftySVP.WordRAM.Compiler
