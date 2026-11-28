import LinftySVP.WordRAM.SignedCompile

/-! # Constant-time access to a dense table of multiword descriptors

The table occupies lane zero, digit arrays lane one, compiler registers lane
two. Each source cell has four descriptor words (positive pointer/length and
negative pointer/length). A native address is decoded only after a source
address-range proof; no search through old writes occurs.
-/

noncomputable section

namespace LinftySVP.WordRAM.Memory

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def address (base cell field : ℕ) : ℕ := laneAddr 0 (base + 4 * cell + field)

theorem address_eq (base cell field : ℕ) :
    address base cell field = 12 * cell + 3 * base + 3 * field := by dsimp [address, laneAddr]; ring

theorem address_lt {base cell field cells : ℕ} (hc : cell < cells) (hf : field < 4) :
    address base cell field < 3 * (base + 4 * cells) := by
  rw [address_eq]
  omega

theorem address_injective {base a b i j : ℕ} (hi : i < 4) (hj : j < 4)
    (h : address base a i = address base b j) : a = b ∧ i = j := by
  dsimp [address, laneAddr] at h
  omega

theorem address_ne_ar (base cell field reg : ℕ) : address base cell field ≠ ar reg := by
  dsimp [address, ar, laneAddr]
  omega

def Descriptor (base cell : ℕ) (value : Signed.Pair) (frontier : ℕ) (m : Memory) : Prop :=
  (∃ p, m (address base cell 0) = p ∧ m (address base cell 1) = value.positive.bits.length ∧
    DigitsAt 1 value.positive.bits p m ∧ p + value.positive.bits.length ≤ frontier) ∧
  (∃ p, m (address base cell 2) = p ∧ m (address base cell 3) = value.negative.bits.length ∧
    DigitsAt 1 value.negative.bits p m ∧ p + value.negative.bits.length ≤ frontier)

def Represents (base cells frontier : ℕ) (source : Algorithm.Memory) (m : Memory) : Prop :=
  (∀ a < cells, Descriptor base a (Signed.Pair.encode (source a)) frontier m) ∧
    ∀ a, cells ≤ a → source a = 0

def loadCode (base pointer positiveSlot negativeSlot : ℕ) : Program :=
  [.load (ar (ptr positiveSlot)) (ar pointer) 12 (3 * base),
   .load (ar (len positiveSlot)) (ar pointer) 12 (3 * base + 3),
   .load (ar (ptr negativeSlot)) (ar pointer) 12 (3 * base + 6),
   .load (ar (len negativeSlot)) (ar pointer) 12 (3 * base + 9)]

def load (base pointer positiveSlot negativeSlot : ℕ) : Block :=
  raw (loadCode base pointer positiveSlot negativeSlot) (by simp [loadCode, Program.Deterministic])

def bank (positiveSlot negativeSlot : ℕ) : Finset ℕ :=
  {ar (ptr positiveSlot), ar (len positiveSlot), ar (ptr negativeSlot), ar (len negativeSlot)}

theorem load_trace (base pointer positiveSlot negativeSlot cell w capacity p q : ℕ)
    (C : Program) (hc : CallCodeAt C p ((load base pointer positiveSlot negativeSlot).code p q))
    (m : Memory) (hptr : m (ar pointer) = cell) (ho : m oneReg = 1)
    (hp : pointer ≠ ptr positiveSlot ∧ pointer ≠ len positiveSlot ∧
      pointer ≠ ptr negativeSlot ∧ pointer ≠ len negativeSlot)
    (hslots : positiveSlot ≠ negativeSlot)
    (hm : usedCells m ≤ capacity)
    (hb : ∀ a ∈ bank positiveSlot negativeSlot, a < capacity) :
    ∃ out, Trace w C capacity (bank positiveSlot negativeSlot) p m 5 q out ∧
      out (ar (ptr positiveSlot)) = m (address base cell 0) ∧
      out (ar (len positiveSlot)) = m (address base cell 1) ∧
      out (ar (ptr negativeSlot)) = m (address base cell 2) ∧
      out (ar (len negativeSlot)) = m (address base cell 3) := by
  let out := directMemory w m (loadCode base pointer positiveSlot negativeSlot)
  have hreg : out oneReg = 1 := by
    dsimp [out, loadCode, directMemory, Instr.exec]
    simp only [Finsupp.update_apply, one_ne_ar, ↓reduceIte, ho]
  have tr := Block.raw_trace _ _ w p q capacity C hc (bank positiveSlot negativeSlot)
    (by intro i hi; simp only [loadCode, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp [Direct, bank]) hb m hm hreg
  have hpl (a b : ℕ) : ptr a ≠ len b := by dsimp [ptr, len]; omega
  have hpp : ptr positiveSlot ≠ ptr negativeSlot := by dsimp [ptr]; omega
  have hll : len positiveSlot ≠ len negativeSlot := by dsimp [len]; omega
  have hdata (k r : ℕ) : 12 * cell + (3 * base + 3 * k) ≠ ar r := by
    dsimp [ar, laneAddr]; omega
  refine ⟨out, by change Trace _ _ _ _ _ _ 5 _ _ at tr; exact tr, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [out, loadCode, directMemory, Instr.exec]
  all_goals simp only [Finsupp.update_apply, ar_eq_ar, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    hptr, hpl, Ne.symm (hpl _ _), hpp, Ne.symm hpp, hll, Ne.symm hll, ↓reduceIte]
  all_goals try simp only [show ∀ r, 12 * cell + 3 * base ≠ ar r from fun r => by
      simpa only [Nat.mul_zero, Nat.add_zero] using hdata 0 r,
    show ∀ r, 12 * cell + (3 * base + 3) ≠ ar r from fun r => by simpa using hdata 1 r,
    show ∀ r, 12 * cell + (3 * base + 6) ≠ ar r from fun r => by simpa using hdata 2 r,
    show ∀ r, 12 * cell + (3 * base + 9) ≠ ar r from fun r => by simpa using hdata 3 r,
    ↓reduceIte]
  all_goals congr 1 <;> dsimp [address, laneAddr] <;> omega

def storeCode (base pointer positiveSlot negativeSlot : ℕ) : Program :=
  [.store (ar pointer) 12 (3 * base) (ar (ptr positiveSlot)),
   .store (ar pointer) 12 (3 * base + 3) (ar (len positiveSlot)),
   .store (ar pointer) 12 (3 * base + 6) (ar (ptr negativeSlot)),
   .store (ar pointer) 12 (3 * base + 9) (ar (len negativeSlot))]

def store (base pointer positiveSlot negativeSlot : ℕ) : Block :=
  raw (storeCode base pointer positiveSlot negativeSlot) (by simp [storeCode, Program.Deterministic])

def tableCells (base cell : ℕ) : Finset ℕ := (Finset.range 4).image (address base cell)

def written (base cell positiveSlot negativeSlot : ℕ) (m : Memory) : Memory :=
  let m1 := m.update (address base cell 0) (m (ar (ptr positiveSlot)))
  let m2 := m1.update (address base cell 1) (m (ar (len positiveSlot)))
  let m3 := m2.update (address base cell 2) (m (ar (ptr negativeSlot)))
  m3.update (address base cell 3) (m (ar (len negativeSlot)))

private theorem stored_preserves (m : Memory) (base cell field value reg : ℕ) :
    (m.update (address base cell field) value) (ar reg) = m (ar reg) := by
  simp [Finsupp.update_apply, Ne.symm (address_ne_ar base cell field reg)]

theorem store_trace (base pointer positiveSlot negativeSlot cell cells w capacity p q : ℕ)
    (C : Program) (hc : CallCodeAt C p ((store base pointer positiveSlot negativeSlot).code p q))
    (m : Memory) (hptr : m (ar pointer) = cell) (ho : m oneReg = 1)
    (hcell : cell < cells) (hcap : 3 * (base + 4 * cells) ≤ capacity)
    (hm : usedCells m ≤ capacity) :
    Trace w C capacity (tableCells base cell) p m 5 q (written base cell positiveSlot negativeSlot m) := by
  let a0 := address base cell 0
  let a1 := address base cell 1
  let a2 := address base cell 2
  let a3 := address base cell 3
  let m1 := m.update a0 (m (ar (ptr positiveSlot)))
  let m2 := m1.update a1 (m (ar (len positiveSlot)))
  let m3 := m2.update a2 (m (ar (ptr negativeSlot)))
  let m4 := m3.update a3 (m (ar (len negativeSlot)))
  let W := tableCells base cell
  have ha (i : ℕ) (hi : i < 4) : address base cell i < capacity :=
    (address_lt hcell hi).trans_le hcap
  have hW (i : ℕ) (hi : i < 4) : address base cell i ∈ W :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hm1 : usedCells m1 ≤ capacity := usedCells_update_le _ _ _ _ hm (ha 0 (by decide))
  have hm2 : usedCells m2 ≤ capacity := usedCells_update_le _ _ _ _ hm1 (ha 1 (by decide))
  have hm3 : usedCells m3 ≤ capacity := usedCells_update_le _ _ _ _ hm2 (ha 2 (by decide))
  have hm4 : usedCells m4 ≤ capacity := usedCells_update_le _ _ _ _ hm3 (ha 3 (by decide))
  have hlookup (i : ℕ) (hi : i < 5) := hc i (by
    change i < 5
    exact hi)
  have h0 : C[p]? = some (.store (ar pointer) 12 (3 * base) (ar (ptr positiveSlot))) := by
    simpa [store, raw, storeCode] using hlookup 0 (by decide)
  have h1 : C[p + 1]? = some (.store (ar pointer) 12 (3 * base + 3) (ar (len positiveSlot))) := by
    simpa [store, raw, storeCode] using hlookup 1 (by decide)
  have h2 : C[p + 2]? = some (.store (ar pointer) 12 (3 * base + 6) (ar (ptr negativeSlot))) := by
    simpa [store, raw, storeCode] using hlookup 2 (by decide)
  have h3 : C[p + 3]? = some (.store (ar pointer) 12 (3 * base + 9) (ar (len negativeSlot))) := by
    simpa [store, raw, storeCode] using hlookup 3 (by decide)
  have h4 : C[p + 4]? = some (.jnz oneReg q) := by
    simpa [store, raw, storeCode] using hlookup 4 (by decide)
  have hread (reg : ℕ) : m1 (ar reg) = m (ar reg) ∧ m2 (ar reg) = m (ar reg) ∧
      m3 (ar reg) = m (ar reg) ∧ m4 (ar reg) = m (ar reg) := by
    dsimp [m1, m2, m3, m4, a0, a1, a2, a3]
    simp only [stored_preserves, and_self]
  have tr4 : Trace w C capacity W (p + 4) m4 1 q m4 :=
    .cons (.jnz oneReg q) h4 (by simp [Ordinary])
      (by
        have ho4 : m4 oneReg = 1 := by
          dsimp [m4, m3, m2, m1, a0, a1, a2, a3]
          simp only [Finsupp.update_apply,
            show oneReg ≠ address base cell 0 by dsimp [oneReg, address, laneAddr]; omega,
            show oneReg ≠ address base cell 1 by dsimp [oneReg, address, laneAddr]; omega,
            show oneReg ≠ address base cell 2 by dsimp [oneReg, address, laneAddr]; omega,
            show oneReg ≠ address base cell 3 by dsimp [oneReg, address, laneAddr]; omega,
            ↓reduceIte, ho]
        simp [Instr.exec, ho4])
      hm4 (outside_refl _ _) (.nil _ _)
  have tr3 : Trace w C capacity W (p + 3) m3 2 q m4 :=
    .cons _ h3 (by simp [Ordinary])
      (by simp only [Instr.exec, (hread pointer).2.2.1, (hread (len negativeSlot)).2.2.1, hptr,
        m4, a3, address_eq]; congr 2 <;> omega)
      hm4 (outside_update _ _ _ _ (hW 3 (by decide))) tr4
  have tr2 : Trace w C capacity W (p + 2) m2 3 q m4 :=
    .cons _ h2 (by simp [Ordinary])
      (by simp only [Instr.exec, (hread pointer).2.1, (hread (ptr negativeSlot)).2.1, hptr,
        m3, a2, address_eq]; congr 2 <;> omega)
      hm3 (outside_update _ _ _ _ (hW 2 (by decide))) tr3
  have tr1 : Trace w C capacity W (p + 1) m1 4 q m4 :=
    .cons _ h1 (by simp [Ordinary])
      (by simp only [Instr.exec, (hread pointer).1, (hread (len positiveSlot)).1, hptr,
        m2, a1, address_eq]; congr 2 <;> omega)
      hm2 (outside_update _ _ _ _ (hW 1 (by decide))) tr2
  exact .cons _ h0 (by simp [Ordinary])
    (by simp only [Instr.exec, hptr, m1, a0, address_eq]; congr 2 <;> omega)
    hm1 (outside_update _ _ _ _ (hW 0 (by decide))) tr1

end LinftySVP.WordRAM.Memory
