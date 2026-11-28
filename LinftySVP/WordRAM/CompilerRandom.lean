import LinftySVP.WordRAM.CompilerIndirect
import LinftySVP.WordRAM.Adapters

/-! # Fair random bits stored in the common signed representation

The random instruction is the existing machine's `randBit`. Its deterministic
continuation stores a canonical signed descriptor in a fixed number of target
steps. Both outcomes share the permanently reserved magnitude digit one.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def randomSuffix (destination : ℕ) : Body :=
  (setNative (ptr 0) 0).seq
    ((asBody (mov (len 0) coinRegister) (plain_mov _ _)).seq
      ((setNative (ptr 1) 0).seq ((setNative (len 1) 0).seq (writePair destination 0 1))))

theorem randomBit_body (destination : ℕ) : randomBit destination =
    (Body.fairBit (ar coinRegister)).seq (randomSuffix destination) := rfl

theorem bool_pair_bounded (bit : Bool) (m : Machine.Memory) (frontier : ℕ)
    (hp : m (ar (ptr 0)) = 0) (hn : m (ar (len 0)) = if bit then 1 else 0)
    (hnp : m (ar (ptr 1)) = 0) (hnn : m (ar (len 1)) = 0)
    (hd : m (laneAddr 1 0) = 1) (hf : 0 < frontier) :
    PairBounded 0 1 (Signed.Pair.encode (if bit then 1 else 0)) frontier m := by
  have hz : (0 : ℕ).bits = [] := rfl
  have hone : (1 : ℕ).bits = [true] := by decide
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
    refine ⟨⟨⟨0, hp, ?_, ?_⟩, ⟨0, hnp, ?_, ?_⟩⟩, ?_, ?_⟩
    · simpa [Signed.Pair.encode, hz] using hn
    · intro i hi
      simp [Signed.Pair.encode, hz] at hi
    · simpa [Signed.Pair.encode, hz] using hnn
    · intro i hi
      simp [Signed.Pair.encode, hz] at hi
    · simp [hp, Signed.Pair.encode, hz]
    · simp [hnp, Signed.Pair.encode, hz]
  · simp only [↓reduceIte] at hn ⊢
    refine ⟨⟨⟨0, hp, ?_, ?_⟩, ⟨0, hnp, ?_, ?_⟩⟩, ?_, ?_⟩
    · simpa [Signed.Pair.encode, hone] using hn
    · intro i hi
      have hi0 : i = 0 := by simpa [Signed.Pair.encode, hone] using hi
      subst i
      simpa [Signed.Pair.encode, hone, digit] using hd
    · simpa [Signed.Pair.encode, hz] using hnn
    · intro i hi
      simp [Signed.Pair.encode, hz] at hi
    · simpa [hp, Signed.Pair.encode, hone] using (show 1 ≤ frontier by omega)
    · simp [hnp, Signed.Pair.encode, hz]

def randomSuffixWrites (destination : ℕ) : Finset ℕ :=
  Memory.bank 0 1 ∪ ({ar pointer} ∪ Memory.tableCells tableBase destination)

theorem random_suffix_trace (destination cells w capacity p q : ℕ) (bit : Bool)
    (source : Algorithm.Memory) (m : Machine.Memory) (C : Program)
    (hc : CallCodeAt C p ((randomSuffix destination).code p q))
    (hi : MemoryInvariant cells source m) (hd : destination < cells)
    (hcoin : m (ar coinRegister) = if bit then 1 else 0)
    (hm : usedCells m ≤ capacity) (hreg : ar 751 < capacity)
    (htable : 3 * (tableBase + 4 * cells) ≤ capacity) (hw : capacity < 2 ^ w) :
    ∃ out, Trace w C capacity (randomSuffixWrites destination) p m 15 q out ∧
      MemoryInvariant cells (source.update destination (if bit then 1 else 0)) out ∧
      out (ar 112) = m (ar 112) ∧ out (ar sourcePC) = m (ar sourcePC) := by
  have hcTail0 := body_second hc
  have hcTail1 := body_second hcTail0
  have hc2 := body_first hcTail1
  have hcTail2 := body_second hcTail1
  have hc3 := body_first hcTail2
  have hbank : ∀ r ∈ ({ptr 0, len 0, ptr 1, len 1} : Finset ℕ), ar r < capacity := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals dsimp [ar, ptr, len, laneAddr] at hreg ⊢; omega
  let m0 := m.update (ar (ptr 0)) 0
  let m1 := m0.update (ar (len 0)) (if bit then 1 else 0)
  let m2 := m1.update (ar (ptr 1)) 0
  let m3 := m2.update (ar (len 1)) 0
  have hi0 := invariant_update cells (ptr 0) 0 source m hi (by decide)
  have hi1 := invariant_update cells (len 0) (if bit then 1 else 0) source m0 hi0 (by decide)
  have hi2 := invariant_update cells (ptr 1) 0 source m1 hi1 (by decide)
  have hi3 := invariant_update cells (len 1) 0 source m2 hi2 (by decide)
  have tr0 := set_native_trace w capacity p (p + 2) (ptr 0) 0 C (body_first hc) m hi.one hm
    (hbank _ (by simp)) (by positivity)
  have hcoin0 : m0 (ar coinRegister) = if bit then 1 else 0 := by
    simpa only [m0, Finsupp.update_apply, ar_eq_ar,
      show coinRegister ≠ ptr 0 by decide, ↓reduceIte] using hcoin
  have tr1 : Trace w C capacity (Memory.bank 0 1) (p + 2) m0 2 (p + 4) m1 := by
    simpa only [hcoin0] using mov_trace w (p + 2) (p + 4) capacity (len 0) coinRegister
      C (body_first hcTail0) (Memory.bank 0 1) m0 (by simp [Memory.bank]) (hbank _ (by simp))
      (tr0.bound hm) hi0.one
  have tr2 := set_native_trace w capacity (p + 4) (p + 6) (ptr 1) 0 C hc2 m1 hi1.one
    (tr1.bound (tr0.bound hm)) (hbank _ (by simp)) (by positivity)
  have tr3 := set_native_trace w capacity (p + 6) (p + 8) (len 1) 0 C hc3 m2 hi2.one
    (tr2.bound (tr1.bound (tr0.bound hm))) (hbank _ (by simp)) (by positivity)
  have hheaders : m3 (ar (ptr 0)) = 0 ∧ m3 (ar (len 0)) = (if bit then 1 else 0) ∧
      m3 (ar (ptr 1)) = 0 ∧ m3 (ar (len 1)) = 0 := by
    simp [m3, m2, m1, m0, Finsupp.update_apply, ar_eq_ar, ptr, len]
  have hpair := bool_pair_bounded bit m3 (m3 (ar 112)) hheaders.1 hheaders.2.1
    hheaders.2.2.1 hheaders.2.2.2 hi3.unit_digit hi3.frontier_positive
  obtain ⟨out, trw, hiw, hfw, hpcw⟩ := write_pair_trace destination 0 1 cells w capacity
    (p + 8) q source m3 _ _ C (body_second hcTail2) hi3 hd hpair (Signed.Pair.canonical_encode _)
      (Signed.Pair.value_encode _) (by decide)
      (tr3.bound (tr2.bound (tr1.bound (tr0.bound hm)))) hreg htable hw
  have hb0 : {ar (ptr 0)} ⊆ randomSuffixWrites destination := by
    simp [Finset.singleton_subset_iff, randomSuffixWrites, Memory.bank]
  have hb1 : Memory.bank 0 1 ⊆ randomSuffixWrites destination := Finset.subset_union_left
  have hb2 : {ar (ptr 1)} ⊆ randomSuffixWrites destination := by
    simp [Finset.singleton_subset_iff, randomSuffixWrites, Memory.bank]
  have hb3 : {ar (len 1)} ⊆ randomSuffixWrites destination := by
    simp [Finset.singleton_subset_iff, randomSuffixWrites, Memory.bank]
  have hbw : {ar pointer} ∪ Memory.tableCells tableBase destination ⊆ randomSuffixWrites destination :=
    Finset.subset_union_right
  refine ⟨out, (((tr0.weaken hb0).trans (tr1.weaken hb1)).trans (tr2.weaken hb2)).trans
    ((tr3.weaken hb3).trans (trw.weaken hbw)), hiw, ?_, ?_⟩
  · rw [hfw]
    simp [m3, m2, m1, m0, Finsupp.update_apply, ar_eq_ar, ptr, len]
  · rw [hpcw]
    simp [m3, m2, m1, m0, Finsupp.update_apply, ar_eq_ar, ptr, len, sourcePC]

structure RandomInputs (destination cells w capacity : ℕ) (source : Algorithm.Memory)
    (m : Machine.Memory) : Prop where
  memory : MemoryInvariant cells source m
  destination_lt : destination < cells
  live : usedCells m ≤ capacity
  registers : ar 751 < capacity
  table : 3 * (tableBase + 4 * cells) ≤ capacity
  words : capacity < 2 ^ w

def RandomSuffixInputs (destination cells w capacity : ℕ) (source : Algorithm.Memory)
    (m : Machine.Memory) : Prop :=
  RandomInputs destination cells w capacity source m ∧
    ∃ bit : Bool, m (ar coinRegister) = if bit then 1 else 0

def randomCoin (destination cells w capacity : ℕ) (source : Algorithm.Memory)
    (hreg : ar 751 < capacity) :
    Call w capacity (Body.fairBit (ar coinRegister)) (RandomInputs destination cells w capacity source) :=
  (Call.fairBit w capacity (ar coinRegister) (by
    dsimp [ar, coinRegister, laneAddr] at hreg ⊢; omega) (one_ne_ar _).symm).restrict _
      (fun _ hi => ⟨hi.memory.one, hi.live⟩)

theorem randomCoin_mid (destination cells w capacity : ℕ) (source : Algorithm.Memory)
    (hreg : ar 751 < capacity) (p q : ℕ) (s : State)
    (hs : RandomInputs destination cells w capacity source s.mem) (z : ℕ × State)
    (hz : z ∈ ((randomCoin destination cells w capacity source hreg).law p q s).support) :
    RandomSuffixInputs destination cells w capacity source z.2.mem := by
  obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have hcoinreg : ar coinRegister < capacity := by
    dsimp [ar, coinRegister, laneAddr] at hreg ⊢
    omega
  refine ⟨⟨invariant_update cells coinRegister (if bit then 1 else 0) source s.mem hs.memory (by decide),
    hs.destination_lt, usedCells_update_le _ _ _ _ hs.live hcoinreg,
    hs.registers, hs.table, hs.words⟩, bit, ?_⟩
  change (s.mem.update (ar coinRegister) (if bit then 1 else 0)) (ar coinRegister) = _
  simp

end LinftySVP.WordRAM.Compiler
