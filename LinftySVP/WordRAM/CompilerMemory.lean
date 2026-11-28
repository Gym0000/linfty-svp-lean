import LinftySVP.WordRAM.DataOperations

/-! # Semantic bridge for the compiler's four-word source-cell table

This file connects the actual descriptor loads/stores to the signed integer
source memory. Arithmetic may change compiler registers and append digits, but
it preserves lane zero and the old digit prefix. These are representation
proofs, rather than additional machine instructions or assumed simulations.
-/

noncomputable section

namespace LinftySVP.WordRAM.Memory

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

/-- Preserve the complete descriptor lane and every already allocated digit.
The prefix bound is logical; physical dense-address bounds remain separate. -/
def Frame (frontier : ℕ) (m out : Machine.Memory) : Prop :=
  (∀ i, out (laneAddr 0 i) = m (laneAddr 0 i)) ∧
    ∀ i < frontier, out (laneAddr 1 i) = m (laneAddr 1 i)

theorem Frame.trans {frontier : ℕ} {m mid out : Machine.Memory}
    (h : Frame frontier m mid) (h' : Frame frontier mid out) : Frame frontier m out :=
  ⟨fun i => (h'.1 i).trans (h.1 i), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩

theorem Frame.of_outside {frontier : ℕ} {m out : Machine.Memory} {W : Finset ℕ}
    (h : Outside W m out) (ht : ∀ i, laneAddr 0 i ∉ W)
    (hd : ∀ i < frontier, laneAddr 1 i ∉ W) : Frame frontier m out :=
  ⟨fun i => h _ (ht i), fun i hi => h _ (hd i hi)⟩

theorem Descriptor.frame {base cell frontier next : ℕ} {value : Signed.Pair}
    {m out : Machine.Memory} (h : Descriptor base cell value frontier m)
    (hframe : Frame frontier m out) (hf : frontier ≤ next) :
    Descriptor base cell value next out := by
  obtain ⟨⟨p, hp, hn, hd, hs⟩, ⟨q, hq, hk, he, ht⟩⟩ := h
  refine ⟨⟨p, (hframe.1 _).trans hp, (hframe.1 _).trans hn, ?_, hs.trans hf⟩,
    ⟨q, (hframe.1 _).trans hq, (hframe.1 _).trans hk, ?_, ht.trans hf⟩⟩
  · intro i hi
    rw [hframe.2 (p + i) (by omega)]
    exact hd i hi
  · intro i hi
    rw [hframe.2 (q + i) (by omega)]
    exact he i hi

theorem Represents.frame {base cells frontier next : ℕ} {source : Algorithm.Memory}
    {m out : Machine.Memory} (h : Represents base cells frontier source m)
    (hframe : Frame frontier m out) (hf : frontier ≤ next) :
    Represents base cells next source out :=
  ⟨fun a ha => (h.1 a ha).frame hframe hf, h.2⟩

theorem frame_of_bank {frontier positiveSlot negativeSlot : ℕ} {m out : Machine.Memory}
    (h : Outside (bank positiveSlot negativeSlot) m out) : Frame frontier m out := by
  apply Frame.of_outside h
  · intro i
    simp only [bank, Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals exact Ne.symm (ar_ne_lane _ 0 _ (by decide))
  · intro i _
    simp only [bank, Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals exact Ne.symm (ar_ne_lane _ 1 _ (by decide))

theorem expressionWrites_off_table (d D f F i : ℕ) :
    laneAddr 0 i ∉ expressionWrites d D f F := by
  simp only [expressionWrites, Finset.mem_union, Finset.mem_image, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, _, he⟩
    exact ar_ne_lane j 0 i (by decide) he
  · rintro ⟨j, _, he⟩
    exact ar_ne_lane j 0 i (by decide) he
  · rintro ⟨j, _, he⟩
    dsimp [laneAddr] at he
    omega

theorem frame_of_signedWrites {op : Signed.Operation} {frontier finish : ℕ}
    {m out : Machine.Memory} (h : Outside (op.writes frontier finish) m out) :
    Frame frontier m out := by
  apply Frame.of_outside h
  · intro i
    simp only [Signed.Operation.writes, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨expressionWrites_off_table 0 op.depth frontier finish i,
      Ne.symm (ar_ne_lane _ 0 _ (by decide)), Ne.symm (ar_ne_lane _ 0 _ (by decide))⟩
  · intro i hi
    simp only [Signed.Operation.writes, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨expressionWrites_off_below hi,
      Ne.symm (ar_ne_lane _ 1 _ (by decide)), Ne.symm (ar_ne_lane _ 1 _ (by decide))⟩

theorem written_outside (base cell positiveSlot negativeSlot : ℕ) (m : Machine.Memory) :
    Outside (tableCells base cell) m (written base cell positiveSlot negativeSlot m) := by
  intro a ha
  have hne (i : ℕ) (hi : i < 4) : a ≠ address base cell i := by
    intro he
    apply ha
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
  simp only [written, Finsupp.update_apply, hne 0 (by decide), hne 1 (by decide),
    hne 2 (by decide), hne 3 (by decide), ↓reduceIte]

theorem written_table (base cell positiveSlot negativeSlot : ℕ) (m : Machine.Memory) :
    written base cell positiveSlot negativeSlot m (address base cell 0) = m (ar (ptr positiveSlot)) ∧
    written base cell positiveSlot negativeSlot m (address base cell 1) = m (ar (len positiveSlot)) ∧
    written base cell positiveSlot negativeSlot m (address base cell 2) = m (ar (ptr negativeSlot)) ∧
    written base cell positiveSlot negativeSlot m (address base cell 3) = m (ar (len negativeSlot)) := by
  have hne (i j : ℕ) (hij : i ≠ j) : address base cell i ≠ address base cell j := by
    dsimp [address, laneAddr]
    omega
  simp [written, Finsupp.update_apply, hne]

theorem written_digits (base cell positiveSlot negativeSlot i : ℕ) (m : Machine.Memory) :
    written base cell positiveSlot negativeSlot m (laneAddr 1 i) = m (laneAddr 1 i) := by
  apply written_outside
  rintro ha
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp ha
  dsimp [address, laneAddr] at he
  omega

/-- Storing a computed pair updates its four table words; its magnitudes are
already present in lane one and must lie below the stated arena frontier. -/
theorem written_descriptor {base cell positiveSlot negativeSlot frontier : ℕ}
    {value : Signed.Pair} {m : Machine.Memory}
    (h : Signed.PairAt positiveSlot negativeSlot value m)
    (hp : m (ar (ptr positiveSlot)) + value.positive.bits.length ≤ frontier)
    (hn : m (ar (ptr negativeSlot)) + value.negative.bits.length ≤ frontier) :
    Descriptor base cell value frontier (written base cell positiveSlot negativeSlot m) := by
  obtain ⟨⟨p, hp0, hp1, hpd⟩, ⟨q, hn0, hn1, hnd⟩⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := written_table base cell positiveSlot negativeSlot m
  refine ⟨⟨p, h0.trans hp0, h1.trans hp1, ?_, by simpa only [hp0] using hp⟩,
    ⟨q, h2.trans hn0, h3.trans hn1, ?_, by simpa only [hn0] using hn⟩⟩
  · intro i hi
    rw [written_digits]
    exact hpd i hi
  · intro i hi
    rw [written_digits]
    exact hnd i hi

theorem written_preserves_descriptor {base cell other positiveSlot negativeSlot frontier : ℕ}
    {value : Signed.Pair} {m : Machine.Memory} (hne : other ≠ cell)
    (h : Descriptor base other value frontier m) :
    Descriptor base other value frontier (written base cell positiveSlot negativeSlot m) := by
  have ht (i : ℕ) (hi : i < 4) :
      written base cell positiveSlot negativeSlot m (address base other i) = m (address base other i) := by
    apply written_outside
    rintro ha
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ha
    have heq := address_injective (Finset.mem_range.mp hj) hi he
    exact hne heq.1.symm
  obtain ⟨⟨p, hp, hn, hd, hs⟩, ⟨q, hq, hk, he, ht'⟩⟩ := h
  refine ⟨⟨p, (ht 0 (by decide)).trans hp, (ht 1 (by decide)).trans hn, ?_, hs⟩,
    ⟨q, (ht 2 (by decide)).trans hq, (ht 3 (by decide)).trans hk, ?_, ht'⟩⟩
  · intro i hi
    rw [written_digits]
    exact hd i hi
  · intro i hi
    rw [written_digits]
    exact he i hi

/-- A canonical signed result changes exactly one virtual integer cell.
Neither magnitude size nor virtual address bounds are silently inferred from
the physical word width; the virtual destination is explicitly in the table. -/
theorem written_represents {base cells cell positiveSlot negativeSlot frontier : ℕ}
    {source : Algorithm.Memory} {value : Signed.Pair} {z : ℤ} {m : Machine.Memory}
    (h : Represents base cells frontier source m) (hc : cell < cells)
    (hpair : Signed.PairAt positiveSlot negativeSlot value m) (hcanon : value.Canonical)
    (hz : value.value = z)
    (hp : m (ar (ptr positiveSlot)) + value.positive.bits.length ≤ frontier)
    (hn : m (ar (ptr negativeSlot)) + value.negative.bits.length ≤ frontier) :
    Represents base cells frontier (source.update cell z)
      (written base cell positiveSlot negativeSlot m) := by
  have hencode : Signed.Pair.encode z = value := by
    rw [← hz]
    exact Signed.canonical_eq_encode hcanon
  constructor
  · intro a ha
    by_cases he : a = cell
    · subst a
      simpa only [Finsupp.update_apply, ↓reduceIte, hencode] using
        (written_descriptor (base := base) (cell := cell) hpair hp hn)
    · simpa only [Finsupp.update_apply, he, ↓reduceIte] using
        written_preserves_descriptor he (h.1 a ha)
  · intro a ha
    have he : a ≠ cell := by omega
    simpa only [Finsupp.update_apply, he, ↓reduceIte] using h.2 a ha

/-- A pure observation of a physical digit interval. No execution or cost is
assigned to this mathematical observation. Only cells satisfying `DigitsAt`
are asserted to decode to their represented value. -/
def readNat (m : Machine.Memory) (pointer length : ℕ) : ℕ :=
  bitsToNat (List.ofFn fun i : Fin length => decide (m (laneAddr 1 (pointer + i)) = 1))

theorem readNat_eq {m : Machine.Memory} {pointer : ℕ} {n : ℕ}
    (h : DigitsAt 1 n.bits pointer m) : readNat m pointer n.bits.length = n := by
  have he : (List.ofFn fun i : Fin n.bits.length =>
      decide (m (laneAddr 1 (pointer + i)) = 1)) = n.bits := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rw [h i hj]
      cases n.bits[i] <;> simp [digit]
  simp only [readNat, he, bitsToNat_bits]

/-- The four physical table words determine a unique observed signed pair. -/
def readPair (base cell : ℕ) (m : Machine.Memory) : Signed.Pair :=
  ⟨readNat m (m (address base cell 0)) (m (address base cell 1)),
    readNat m (m (address base cell 2)) (m (address base cell 3))⟩

def readInt (base cell : ℕ) (m : Machine.Memory) : ℤ := (readPair base cell m).value

theorem Descriptor.readPair {base cell frontier : ℕ} {value : Signed.Pair}
    {m : Machine.Memory} (h : Descriptor base cell value frontier m) :
    Memory.readPair base cell m = value := by
  obtain ⟨⟨p, hp, hn, hd, _⟩, ⟨q, hq, hk, he, _⟩⟩ := h
  apply Signed.Pair.ext
  · simpa only [Memory.readPair, hp, hn] using readNat_eq hd
  · simpa only [Memory.readPair, hq, hk] using readNat_eq he

theorem Descriptor.readInt {base cell frontier : ℕ} {value : Signed.Pair}
    {m : Machine.Memory} (h : Descriptor base cell value frontier m) :
    Memory.readInt base cell m = value.value := by
  rw [Memory.readInt, h.readPair]

theorem Represents.readInt {base cells frontier : ℕ} {source : Algorithm.Memory}
    {m : Machine.Memory} (h : Represents base cells frontier source m)
    (a : ℕ) (ha : a < cells) : Memory.readInt base a m = source a := by
  simpa only [Signed.Pair.value_encode] using (h.1 a ha).readInt

/-- The finite source prefix, decoded as a mathematical observation. It is
zero outside the owned table even if physical memory contains unrelated data. -/
def decode (base cells : ℕ) (m : Machine.Memory) : Algorithm.Memory :=
  Finsupp.onFinset (Finset.range cells)
    (fun a => if a < cells then readInt base a m else 0) (by
      intro a ha
      apply Finset.mem_range.mpr
      by_contra he
      simp only [he, ↓reduceIte, ne_eq, not_true_eq_false] at ha)

@[simp] theorem decode_apply (base cells a : ℕ) (m : Machine.Memory) :
    decode base cells m a = if a < cells then readInt base a m else 0 :=
  Finsupp.onFinset_apply

theorem Represents.decode {base cells frontier : ℕ} {source : Algorithm.Memory}
    {m : Machine.Memory} (h : Represents base cells frontier source m) :
    Memory.decode base cells m = source := by
  ext a
  by_cases ha : a < cells
  · simp only [decode_apply, ha, ↓reduceIte]
    exact h.readInt a ha
  · simp only [decode_apply, ha, ↓reduceIte]
    exact (h.2 a (by omega)).symm

end LinftySVP.WordRAM.Memory
