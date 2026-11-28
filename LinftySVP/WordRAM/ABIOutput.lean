import LinftySVP.WordRAM.CompilerRead
import FastersvpLean.GDD26.ComposeEpilogueProof

/-! # Charged serialization of descriptor-backed tagged output

The header is decoded by the existing charged native-address decoder.  A fixed
ascending loop then reads each positive magnitude length and writes its Boolean
bit into lane zero.  For the standard tags 1 and 2, the lengths are respectively
1 and 2.  Ascending writes lie below every descriptor still to be read.  The
frozen output epilogue protects its low scratch cells while making the final
contiguous native output buffer.
-/

noncomputable section

namespace LinftySVP.WordRAM.ABIOutput

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def indexReg : ℕ := ar 351
def testReg : ℕ := ar 352
def valueReg : ℕ := ar 353

def stage : Body where
  size := 10
  code p q :=
    [.load 0 (ar Compiler.pointer) 0 (ar Compiler.pointer), .const indexReg 0,
     .lt testReg indexReg 0, .jnz testReg (p + 5), .jnz oneReg q,
     .add indexReg indexReg oneReg,
     .load valueReg indexReg 12 (3 * Compiler.tableBase + 3),
     .lt valueReg oneReg valueReg, .store indexReg 3 0 valueReg,
     .jnz oneReg (p + 2)]
  sized _ _ := rfl
  oracleFree _ _ := by simp [Program.OracleFree]

private theorem outside_of_bound {m out : Machine.Memory} {B : ℕ}
    (hm : usedCells m ≤ B) (ho : usedCells out ≤ B) : Outside (Finset.range B) m out := by
  intro a ha
  have hab : B ≤ a := by simpa using ha
  have hz (n : Machine.Memory) (hn : usedCells n ≤ B) : n a = 0 := by
    by_contra h
    have := (usedCells_le_iff n B).mp hn a h
    omega
  rw [hz m hm, hz out ho]

private theorem single {w B p q : ℕ} {C : Program} {m out : Machine.Memory} {i : Instr}
    (hc : C[p]? = some i) (hi : Ordinary i) (he : i.exec w p m = (q, out))
    (hm : usedCells m ≤ B) (ho : usedCells out ≤ B) :
    Trace w C B (Finset.range B) p m 1 q out :=
  .cons i hc hi he ho (outside_of_bound hm ho) (.nil _ _)

def bit (source : Algorithm.Memory) (j : ℕ) : ℕ :=
  if 1 < (source j).toNat.bits.length then 1 else 0

structure StageInvariant (source : Algorithm.Memory) (length i : ℕ)
    (m : Machine.Memory) : Prop where
  header : m 0 = length
  one : m oneReg = 1
  index : m indexReg = i
  unread : ∀ j, i < j → j ≤ length →
    m (Memory.address Compiler.tableBase j 1) = (source j).toNat.bits.length
  copied : ∀ j, 1 ≤ j → j ≤ i → m (laneAddr 0 j) = bit source j

private theorem stage_iteration (source : Algorithm.Memory) (length i w B p q : ℕ)
    (C : Program) (hc : CallCodeAt C p (stage.code p q)) (m : Machine.Memory)
    (hi : StageInvariant source length i m) (hmore : i < length)
    (hword : length < 2 ^ w) (hm : usedCells m ≤ B)
    (hreg : valueReg < B) (hout : 3 * (length + 1) ≤ B) :
    ∃ out, Trace w C B (Finset.range B) (p + 2) m 7 (p + 2) out ∧
      StageInvariant source length (i + 1) out := by
  have hmi : m 1058 = i := hi.index
  have hmo1 : m 2 = 1 := hi.one
  have hlane (j : ℕ) : 2 ≠ 3 * (j + 1) ∧ 1058 ≠ 3 * (j + 1) := by omega
  let m1 := m.update testReg 1
  let m2 := m1.update indexReg (i + 1)
  let v := (source (i + 1)).toNat.bits.length
  let m3 := m2.update valueReg v
  let m4 := m3.update valueReg (bit source (i + 1))
  let out := m4.update (laneAddr 0 (i + 1)) (bit source (i + 1))
  have hidx : indexReg < B := by dsimp [indexReg, valueReg, ar, laneAddr] at *; omega
  have htst : testReg < B := by dsimp [testReg, valueReg, ar, laneAddr] at *; omega
  have hd : laneAddr 0 (i + 1) < B := by dsimp [laneAddr]; omega
  have hm1 : usedCells m1 ≤ B := usedCells_update_le _ _ _ _ hm htst
  have hm2 : usedCells m2 ≤ B := usedCells_update_le _ _ _ _ hm1 hidx
  have hm3 : usedCells m3 ≤ B := usedCells_update_le _ _ _ _ hm2 hreg
  have hm4 : usedCells m4 ≤ B := usedCells_update_le _ _ _ _ hm3 hreg
  have hmo : usedCells out ≤ B := usedCells_update_le _ _ _ _ hm4 hd
  have hlookup (j : ℕ) (hj : j < 10) := hc j (by simpa [stage] using hj)
  have ht : C[p + 2]? = some (.lt testReg indexReg 0) := hlookup 2 (by decide)
  have hj : C[p + 3]? = some (.jnz testReg (p + 5)) := hlookup 3 (by decide)
  have ha : C[p + 5]? = some (.add indexReg indexReg oneReg) := hlookup 5 (by decide)
  have hl : C[p + 6]? = some (.load valueReg indexReg 12 (3 * Compiler.tableBase + 3)) :=
    hlookup 6 (by decide)
  have hb : C[p + 7]? = some (.lt valueReg oneReg valueReg) := hlookup 7 (by decide)
  have hs : C[p + 8]? = some (.store indexReg 3 0 valueReg) := hlookup 8 (by decide)
  have hr : C[p + 9]? = some (.jnz oneReg (p + 2)) := hlookup 9 (by decide)
  have tr1 := single (w := w) ht (by simp [Ordinary])
    (show Instr.exec w (p + 2) m (.lt testReg indexReg 0) = (p + 3, m1) from by
      simp [Instr.exec, hi.index, hi.header, hmore, m1]) hm hm1
  have tr2 := single (w := w) hj (by simp [Ordinary])
    (show Instr.exec w (p + 3) m1 (.jnz testReg (p + 5)) = (p + 5, m1) from by
      simp [Instr.exec, m1]) hm1 hm1
  have tr3 := single (w := w) ha (by simp [Ordinary])
    (show Instr.exec w (p + 5) m1 (.add indexReg indexReg oneReg) = (p + 6, m2) from by
      simp [Instr.exec, m1, m2, indexReg, testReg, oneReg, ar, laneAddr,
        Finsupp.update_apply, hmi, hmo1, Nat.mod_eq_of_lt (show i + 1 < 2 ^ w by omega)])
    hm1 hm2
  have hlen : m2 (12 * (i + 1) + (3 * Compiler.tableBase + 3)) = v := by
    dsimp [m2, m1]
    simp only [Finsupp.update_apply]
    rw [if_neg (by dsimp [indexReg, ar, laneAddr, Compiler.tableBase]; omega),
      if_neg (by dsimp [testReg, ar, laneAddr, Compiler.tableBase]; omega)]
    simpa only [Memory.address_eq, Nat.mul_one, Nat.add_assoc] using
      hi.unread (i + 1) (by omega) (by omega)
  have tr4 := single (w := w) hl (by simp [Ordinary])
    (show Instr.exec w (p + 6) m2 (.load valueReg indexReg 12 (3 * Compiler.tableBase + 3)) =
      (p + 7, m3) from by
      simp [Instr.exec, m2, m3, Finsupp.update_apply, hlen]) hm2 hm3
  have tr5 := single (w := w) hb (by simp [Ordinary])
    (show Instr.exec w (p + 7) m3 (.lt valueReg oneReg valueReg) = (p + 8, m4) from by
      simp [Instr.exec, m3, m2, m1, m4, bit, v, valueReg, indexReg, testReg,
        oneReg, ar, laneAddr, Finsupp.update_apply, hmo1]) hm3 hm4
  have tr6 := single (w := w) hs (by simp [Ordinary])
    (show Instr.exec w (p + 8) m4 (.store indexReg 3 0 valueReg) = (p + 9, out) from by
      simp [Instr.exec, m4, m3, m2, m1, out, indexReg, testReg, valueReg,
        ar, laneAddr, Finsupp.update_apply]) hm4 hmo
  have tr7 := single (w := w) hr (by simp [Ordinary])
    (show Instr.exec w (p + 9) out (.jnz oneReg (p + 2)) = (p + 2, out) from by
      simp [Instr.exec, out, m4, m3, m2, m1, indexReg, testReg, valueReg,
        oneReg, ar, laneAddr, Finsupp.update_apply, hmo1, (hlane i).1]) hmo hmo
  refine ⟨out, by convert (((((tr1.trans tr2).trans tr3).trans tr4).trans tr5).trans tr6).trans tr7 using 1,
    ?_⟩
  constructor
  · simpa [out, m4, m3, m2, m1, laneAddr, indexReg, testReg, valueReg, ar,
      Finsupp.update_apply] using hi.header
  · simpa [out, m4, m3, m2, m1, laneAddr, indexReg, testReg, valueReg, oneReg, ar,
      Finsupp.update_apply, (hlane i).1] using hi.one
  · simp [out, m4, m3, m2, m1, laneAddr, indexReg, testReg, valueReg, ar,
      Finsupp.update_apply, (hlane i).2]
  · intro j hj hj'
    simp only [out, m4, m3, m2, m1, Finsupp.update_apply]
    rw [if_neg (by dsimp [Memory.address, laneAddr, Compiler.tableBase]; omega),
      if_neg (by dsimp [Memory.address, laneAddr, valueReg, ar]; omega),
      if_neg (by dsimp [Memory.address, laneAddr, valueReg, ar]; omega),
      if_neg (by dsimp [Memory.address, laneAddr, indexReg, ar]; omega),
      if_neg (by dsimp [Memory.address, laneAddr, testReg, ar]; omega)]
    exact hi.unread j (by omega) hj'
  · intro j hj hj'
    by_cases he : j = i + 1
    · subst j; simp [out]
    · simp only [out, m4, m3, m2, m1, Finsupp.update_apply]
      rw [if_neg (by dsimp [laneAddr]; omega),
        if_neg (by dsimp [laneAddr, valueReg, ar]; omega),
        if_neg (by dsimp [laneAddr, valueReg, ar]; omega),
        if_neg (by dsimp [laneAddr, indexReg, ar]; omega),
        if_neg (by dsimp [laneAddr, testReg, ar]; omega)]
      exact hi.copied j hj (by omega)

private theorem stage_iterations (source : Algorithm.Memory) (length n i w B p q : ℕ)
    (C : Program) (hc : CallCodeAt C p (stage.code p q)) (m : Machine.Memory)
    (hi : StageInvariant source length i m) (hn : i + n ≤ length)
    (hword : length < 2 ^ w) (hm : usedCells m ≤ B)
    (hreg : valueReg < B) (hout : 3 * (length + 1) ≤ B) :
    ∃ out, Trace w C B (Finset.range B) (p + 2) m (7 * n) (p + 2) out ∧
      StageInvariant source length (i + n) out := by
  induction n generalizing i m with
  | zero => exact ⟨m, by simpa using Trace.nil (p + 2) m, by simpa using hi⟩
  | succ n ih =>
    obtain ⟨mid, tr, hmid⟩ := stage_iteration source length i w B p q C hc m hi (by omega)
      hword hm hreg hout
    obtain ⟨out, rest, ho⟩ := ih (i + 1) mid hmid (by omega) (tr.bound hm)
    refine ⟨out, ?_, by convert ho using 1 <;> omega⟩
    convert tr.trans rest using 1 <;> omega

/-- The staging loop reads the runtime length and performs exactly seven
ordinary instructions per output bit.  Its loop invariant explicitly protects
all descriptors which have not yet been read. -/
theorem stage_trace (source : Algorithm.Memory) (length w B p q : ℕ)
    (C : Program) (hc : CallCodeAt C p (stage.code p q)) (m : Machine.Memory)
    (hlen : m (ar Compiler.pointer) = length) (hone : m oneReg = 1)
    (htable : ∀ j, 0 < j → j ≤ length →
      m (Memory.address Compiler.tableBase j 1) = (source j).toNat.bits.length)
    (hword : length < 2 ^ w) (hm : usedCells m ≤ B)
    (hreg : valueReg < B) (hout : 3 * (length + 1) ≤ B) :
    ∃ out, Trace w C B (Finset.range B) p m (5 + 7 * length) q out ∧
      out 0 = length ∧
      ∀ j, 1 ≤ j → j ≤ length → out (laneAddr 0 j) = bit source j := by
  let m1 := m.update 0 length
  let m2 := m1.update indexReg 0
  have hidx : indexReg < B := by dsimp [indexReg, valueReg, ar, laneAddr] at *; omega
  have htst : testReg < B := by dsimp [testReg, valueReg, ar, laneAddr] at *; omega
  have hm1 : usedCells m1 ≤ B := usedCells_update_le _ _ _ _ hm (by omega)
  have hm2 : usedCells m2 ≤ B := usedCells_update_le _ _ _ _ hm1 hidx
  have hlookup (j : ℕ) (hj : j < 10) := hc j (by simpa [stage] using hj)
  have hc0 : C[p]? = some (.load 0 (ar Compiler.pointer) 0 (ar Compiler.pointer)) := by
    simpa [stage] using hlookup 0 (by decide)
  have tr0 := single (w := w) hc0 (by simp [Ordinary])
    (show Instr.exec w p m (.load 0 (ar Compiler.pointer) 0 (ar Compiler.pointer)) =
      (p + 1, m1) from by simp [Instr.exec, m1, hlen]) hm hm1
  have tr1 := single (w := w) (hlookup 1 (by decide)) (by simp [Ordinary])
    (show Instr.exec w (p + 1) m1 (.const indexReg 0) = (p + 2, m2) from by
      simp [Instr.exec, m2]) hm1 hm2
  have hinv : StageInvariant source length 0 m2 := by
    constructor
    · simp [m2, m1, indexReg, ar, laneAddr]
    · simpa [m2, m1, indexReg, oneReg, ar, laneAddr, Finsupp.update_apply] using hone
    · simp [m2]
    · intro j hj hj'
      simp only [m2, m1, Finsupp.update_apply]
      rw [if_neg (by dsimp [Memory.address, indexReg, ar, laneAddr]; omega),
        if_neg (by dsimp [Memory.address, Compiler.tableBase, laneAddr]; omega)]
      exact htable j hj hj'
    · intro j hj hj'; omega
  obtain ⟨mid, trm, hmid⟩ := stage_iterations source length length 0 w B p q C hc m2 hinv
    (by omega) hword hm2 hreg hout
  let out := mid.update testReg 0
  have hmidcap := trm.bound hm2
  have hocap : usedCells out ≤ B := usedCells_update_le _ _ _ _ hmidcap htst
  have tre0 := single (w := w) (hlookup 2 (by decide)) (by simp [Ordinary])
    (show Instr.exec w (p + 2) mid (.lt testReg indexReg 0) = (p + 3, out) from by
      simp [Instr.exec, hmid.index, hmid.header, out]) hmidcap hocap
  have tre1 := single (w := w) (hlookup 3 (by decide)) (by simp [Ordinary])
    (show Instr.exec w (p + 3) out (.jnz testReg (p + 5)) = (p + 4, out) from by
      simp [Instr.exec, out]) hocap hocap
  have hone' : out oneReg = 1 := by
    simpa [out, testReg, oneReg, ar, laneAddr, Finsupp.update_apply] using hmid.one
  have tre2 := single (w := w) (hlookup 4 (by decide)) (by simp [Ordinary])
    (show Instr.exec w (p + 4) out (.jnz oneReg q) = (q, out) from by
      simp [Instr.exec, hone']) hocap hocap
  refine ⟨out, ?_, ?_, ?_⟩
  · convert ((((tr0.trans tr1).trans trm).trans tre0).trans tre1).trans tre2 using 1 <;> omega
  · simpa [out, testReg, ar, laneAddr, Finsupp.update_apply] using hmid.header
  · intro j hj hj'
    rw [show out (laneAddr 0 j) = mid (laneAddr 0 j) by
      simp [out, Finsupp.update_apply,
        show laneAddr 0 j ≠ testReg by dsimp [laneAddr, testReg, ar]; omega]]
    exact hmid.copied j hj (by omega)

def serialBody : Body := (Compiler.readAddress 0).seq stage

def work (source : Algorithm.Memory) : ℕ :=
  13 * (source 0).toNat.bits.length + 52 + 13 * (source 0).toNat

private theorem seq_deterministic (a b : Body) (p q : ℕ)
    (ha : ∀ p q, (a.code p q).Deterministic)
    (hb : ∀ p q, (b.code p q).Deterministic) : ((a.seq b).code p q).Deterministic := by
  intro i hi r
  rcases List.mem_append.mp hi with hi | hi
  · exact ha _ _ i hi r
  · exact hb _ _ i hi r

theorem prefix_deterministic (p q : ℕ) : (serialBody.code p q).Deterministic := by
  apply seq_deterministic
  · intro p q
    unfold Compiler.readAddress
    apply seq_deterministic
    · intro p q
      unfold Compiler.readCell
      apply seq_deterministic
      · exact (set _ _).deterministic
      · exact (Memory.load _ _ _ _).deterministic
    · exact (decode _ _).deterministic
  · intro p q
    simp [stage, Program.Deterministic]

private theorem bit_correct (source : Algorithm.Memory) (hs : Algorithm.WellFormedBuffer source)
    (j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ (source 0).toNat) :
    (bit source j != 0) = decide (source j = 2) := by
  have he := hs.2 ⟨j - 1, by omega⟩
  have hj' : 1 + (j - 1) = j := by omega
  simp only [hj'] at he
  rcases he with he | he
  · rw [bit, he]
    decide
  · rw [bit, he]
    decide

/-- Mathematical observation of the already executed lane-zero writes.  This
does not replace either the staging program or the final copying epilogue. -/
def laneZero (m : Machine.Memory) : Machine.Memory :=
  Finsupp.comapDomain (laneAddr 0) m (laneAddr_injective 0).injOn

theorem laneZero_rel (m : Machine.Memory) : LaneRel 0 (laneZero m) m := by
  intro a
  rfl

private theorem staged_output (source : Algorithm.Memory) (m : Machine.Memory)
    (hs : Algorithm.WellFormedBuffer source) (hh : m 0 = (source 0).toNat)
    (hb : ∀ j, 1 ≤ j → j ≤ (source 0).toNat →
      m (laneAddr 0 j) = bit source j) :
    readOutput (laneZero m) = Algorithm.readBits source := by
  apply List.ext_getElem
  · simp [readOutput, Algorithm.readBits, laneZero, Finsupp.comapDomain, laneAddr, hh]
  · intro i hi hj
    have hil : i < (source 0).toNat := by simpa [Algorithm.readBits] using hj
    simp only [readOutput, List.getElem_map, List.getElem_range,
      Algorithm.readBits, List.getElem_ofFn]
    change (m (laneAddr 0 (1 + i)) != 0) = decide (source (1 + i) = 2)
    rw [hb (1 + i) (by omega) (by omega)]
    simpa using bit_correct source hs (1 + i) (by omega) (by omega)

structure Inputs (source : Algorithm.Memory) (cells w capacity : ℕ)
    (m : Machine.Memory) : Prop where
  memory : Compiler.MemoryInvariant cells source m
  buffer : Algorithm.WellFormedBuffer source
  length : (source 0).toNat < cells
  live : usedCells m ≤ capacity
  registers : ar 751 < capacity
  table : 3 * (Compiler.tableBase + 4 * cells) ≤ capacity
  arena : 3 * m (ar 112) ≤ capacity
  words : capacity < 2 ^ w
  five : 5 ≤ w

/-- A charged descriptor read followed by the actual staging program. -/
theorem prefix_trace (source : Algorithm.Memory) (cells w capacity p q : ℕ)
    (C : Program) (hc : CallCodeAt C p (serialBody.code p q)) (m : Machine.Memory)
    (hi : Inputs source cells w capacity m) :
    ∃ out, Trace w C capacity (Finset.range capacity) p m
      (13 * (source 0).toNat.bits.length + 20 + 7 * (source 0).toNat) q out ∧
      readOutput (laneZero out) = Algorithm.readBits source ∧
      (laneZero out) 0 = (source 0).toNat := by
  have hlengthCells := hi.length
  have hwords := hi.words
  obtain ⟨loaded, trl, hil, hlen, _, _⟩ := Compiler.read_address_trace 0 cells w capacity p
    (p + (Compiler.readAddress 0).size) source m C (Compiler.body_first hc) hi.memory
    (by omega) hi.length hi.live hi.registers hi.table hi.arena hi.words
  have hlength : (source 0).toNat < 2 ^ w := by
    have ht := hi.table
    dsimp [Compiler.tableBase] at ht
    omega
  have htable : ∀ j, 0 < j → j ≤ (source 0).toNat →
      loaded (Memory.address Compiler.tableBase j 1) = (source j).toNat.bits.length := by
    intro j hj hj'
    obtain ⟨⟨_, _, h, _, _⟩, _⟩ := hil.table.1 j (by omega)
    simpa [Signed.Pair.encode] using h
  obtain ⟨out, trs, hhead, hbits⟩ := stage_trace source (source 0).toNat w capacity
    (p + (Compiler.readAddress 0).size) q C (Compiler.body_second hc) loaded hlen hil.one htable
    hlength (trl.bound hi.live) (by
      have hh := hi.registers
      dsimp [valueReg, ar, laneAddr] at *
      omega) (by
      have hh := hi.table
      dsimp [Compiler.tableBase] at hh
      omega)
  have hsub : Compiler.addressWrites ⊆ Finset.range capacity := by
    intro a ha
    simp only [Compiler.addressWrites, Finset.mem_union, Finset.mem_singleton,
      Memory.bank, Finset.mem_insert, decodeFrame] at ha
    rcases ha with ((rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl)
    all_goals simp only [Finset.mem_range]
    all_goals have hh := hi.registers
    all_goals dsimp [Compiler.pointer, ptr, len, ar, laneAddr] at *
    all_goals omega
  refine ⟨out, ?_, staged_output source out hi.buffer hhead hbits, ?_⟩
  · convert (trl.weaken hsub).trans trs using 1 <;> omega
  · exact hhead

end LinftySVP.WordRAM.ABIOutput
