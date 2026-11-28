import LinftySVP.WordRAM.CompilerIndirect

/-! # Signed conditional jumps with actual variable-length target execution -/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

theorem positive_digits_zero (z : ℤ) : z.toNat.bits.length = 0 ↔ z ≤ 0 := by
  rw [Nat.size_eq_bits_len _, Nat.size_eq_zero]
  omega

theorem jumpBody_body (condition target next targetLabel nextLabel : ℕ) :
    jumpBody condition target next targetLabel nextLabel = (readCell pointer condition).seq
      (asBody (Block.branch (ar (len 0))
        (set sourcePC target ⋙ Block.jump targetLabel)
        (set sourcePC next ⋙ Block.jump nextLabel)) (by
        apply plain_branch
        all_goals apply plain_seq
        all_goals first | apply plain_set | intro p q; simp [Block.jump, Program.OracleFree])) := by
  simp only [jumpBody, readCell, body_seq_assoc]

theorem set_jump_trace (value target w capacity p q : ℕ) (C : Program)
    (hc : CallCodeAt C p ((set sourcePC value ⋙ Block.jump target).code p q))
    (m : Machine.Memory) (ho : m oneReg = 1) (hm : usedCells m ≤ capacity)
    (hreg : ar sourcePC < capacity) (hv : value < 2 ^ w) :
    Trace w C capacity {ar sourcePC} p m 3 target (m.update (ar sourcePC) value) := by
  have trs := set_trace w p (p + 2) capacity sourcePC value C (Block.codeAt_left hc)
    {ar sourcePC} m (by simp) hreg hm ho hv
  have trj := Block.jump_trace w (p + 2) q target capacity C (Block.codeAt_right hc)
    {ar sourcePC} (m.update (ar sourcePC) value)
    (by simp [Finsupp.update_apply, one_ne_ar, ho]) (trs.bound hm)
  exact trs.trans trj

def jumpWrites : Finset ℕ := ({ar pointer} ∪ Memory.bank 0 1) ∪ {ar sourcePC}

theorem jump_trace (condition target next targetLabel nextLabel cells w capacity p q : ℕ)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((jumpBody condition target next targetLabel nextLabel).code p q))
    (hi : MemoryInvariant cells source m) (ha : condition < cells)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w)
    (htarget : target < 2 ^ w) (hnext : next < 2 ^ w) :
    ∃ out, Trace w C capacity jumpWrites p m (if 0 < source condition then 11 else 12)
      (if 0 < source condition then targetLabel else nextLabel) out ∧
      MemoryInvariant cells source out ∧ out (ar 112) = m (ar 112) ∧
      out (ar sourcePC) = if 0 < source condition then target else next := by
  rw [jumpBody_body] at hc
  obtain ⟨loaded, trl, hil, hpair, hfl, _⟩ := read_cell_trace pointer condition cells w capacity p
    (p + (readCell pointer condition).size) source m C (body_first hc) hi (Or.inl rfl)
      ha hm hreg htable hw
  have hcBranch := body_second hc
  obtain ⟨⟨⟨_, _, hlen, _⟩, _⟩, _, _⟩ := hpair
  have hlen' : loaded (ar (len 0)) = (source condition).toNat.bits.length := hlen
  have hcapPC : ar sourcePC < capacity := by
    have h := hreg
    dsimp [ar, sourcePC, laneAddr] at h ⊢
    omega
  have hf (value : ℕ) : (loaded.update (ar sourcePC) value) (ar 112) = m (ar 112) := by
    simp [Finsupp.update_apply, ar_eq_ar, sourcePC, hfl]
  by_cases hpos : 0 < source condition
  · have hnonzero : loaded (ar (len 0)) ≠ 0 := by
      rw [hlen']
      intro hz
      have := (positive_digits_zero _).mp hz
      omega
    have trSet := set_jump_trace target targetLabel w capacity _ q C
      (Block.branch_yes_codeAt hcBranch) loaded hil.one (trl.bound hm) hcapPC htarget
    have trBranch := Block.branch_yes_trace hcBranch hnonzero (trl.bound hm) trSet
    refine ⟨loaded.update (ar sourcePC) target, ?_,
      invariant_update cells sourcePC target source loaded hil (by decide), hf target, ?_⟩
    · simpa only [hpos, ↓reduceIte, jumpWrites, Nat.reduceAdd] using
        (trl.weaken Finset.subset_union_left).trans (trBranch.weaken Finset.subset_union_right)
    · simp [hpos]
  · have hzero : loaded (ar (len 0)) = 0 := by rw [hlen', positive_digits_zero]; omega
    have trSet := set_jump_trace next nextLabel w capacity _ q C
      (Block.branch_no_codeAt hcBranch) loaded hil.one (trl.bound hm) hcapPC hnext
    have trBranch := Block.branch_no_trace hcBranch hzero hil.one (trl.bound hm) trSet
    refine ⟨loaded.update (ar sourcePC) next, ?_,
      invariant_update cells sourcePC next source loaded hil (by decide), hf next, ?_⟩
    · simpa only [hpos, ↓reduceIte, jumpWrites, Nat.reduceAdd] using
        (trl.weaken Finset.subset_union_left).trans (trBranch.weaken Finset.subset_union_right)
    · simp [hpos]

end LinftySVP.WordRAM.Compiler
