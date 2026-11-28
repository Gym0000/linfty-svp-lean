import LinftySVP.WordRAM.CompilerBudget
import LinftySVP.WordRAM.CompilerData
import LinftySVP.WordRAM.CompilerRandom
import LinftySVP.WordRAM.CompilerState
import LinftySVP.WordRAM.Safety

/-! # Source prefix bounds and the compiler's physical arena

An address bound is a bound on the actual source address, including addresses
decoded by indirect instructions. No bound on sparse support cardinality is
used. Source conditions below contain no target execution or simulation law.
-/

noncomputable section

namespace LinftySVP.WordRAM

namespace Source

theorem run_succ_right (P : Algorithm.Program) (k : ℕ) (initial : Configuration) :
    run P (k + 1) initial = (run P k initial).bind (step P) := by
  induction k generalizing initial with
  | zero => simp [run, Backend.sourceRun]
  | succ k ih =>
    change (step P initial).bind (run P (k + 1)) =
      ((step P initial).bind (run P k)).bind (step P)
    rw [PMF.bind_bind]
    exact congrArg ((step P initial).bind) (funext ih)

theorem run_step_support (P : Algorithm.Program) (k : ℕ)
    (initial source target : Configuration)
    (hs : source ∈ (run P k initial).support)
    (ht : target ∈ (step P source).support) :
    target ∈ (run P (k + 1) initial).support := by
  rw [run_succ_right]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨source, hs, ht⟩

theorem initial_support (P : Algorithm.Program) (initial : Configuration) :
    initial ∈ (run P 0 initial).support := by
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

end Source

namespace Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

/-- Conditions on precisely the source addresses and operands consumed by one
opcode. Indirect pointers are bounded after `Int.toNat`, including negatives. -/
def InstructionBounds (cells L : ℕ) (source : Algorithm.Memory) : SourceInstr → Prop
  | .const d z => d < cells ∧ Algorithm.bits z ≤ L
  | .add d a b | .sub d a b | .mul d a b | .ediv d a b | .emod d a b =>
      d < cells ∧ a < cells ∧ b < cells ∧
        Algorithm.bits (source a) ≤ L ∧ Algorithm.bits (source b) ≤ L
  | .load d a => d < cells ∧ a < cells ∧ (source a).toNat < cells ∧
      Algorithm.bits (source a) ≤ L
  | .store a v => a < cells ∧ v < cells ∧ (source a).toNat < cells ∧
      Algorithm.bits (source a) ≤ L
  | .jmpPos a _ => a < cells
  | .randBit d => d < cells
  | .halt => True

/-- An all-path contract stated entirely in the independent source machine.
The initial memory must vanish outside the physical descriptor prefix. Every
active reachable opcode supplies its own static and effective address ranges
and local operand widths. There is no sparse-space-to-dense-space inference. -/
structure SourceBounds (P : SourceProgram) (initial : Source.Configuration)
    (steps cells L : ℕ) : Prop where
  pc : initial.pc ≤ P.length
  initial_range : ∀ a, cells ≤ a → initial.mem a = 0
  instruction : ∀ k < steps, ∀ source ∈ (Source.run P k initial).support,
    source.halted = false → ∀ i, P[source.pc]? = some i →
      InstructionBounds cells L source.mem i

theorem source_active_before_horizon (P : SourceProgram) (initial source : Source.Configuration)
    (steps k : ℕ) (hk : k ≤ steps)
    (hs : source ∈ (Source.run P k initial).support) (ha : source.halted = false)
    (hh : ∀ s ∈ (Source.run P steps initial).support, s.halted = true) : k < steps := by
  by_contra hn
  have he : k = steps := by omega
  subst k
  have := hh source hs
  simp [ha] at this

theorem source_range_update (source : Algorithm.Memory) (cells destination : ℕ) (value : ℤ)
    (hs : ∀ a, cells ≤ a → source a = 0) (hd : destination < cells) :
    ∀ a, cells ≤ a → source.update destination value a = 0 := by
  intro a ha
  have hn : a ≠ destination := by omega
  simp only [Finsupp.update_apply, hn, ↓reduceIte, hs a ha]

theorem instruction_exec_range (i : SourceInstr) (source : Algorithm.Memory)
    (pc cells L : ℕ) (hs : ∀ a, cells ≤ a → source a = 0)
    (hi : InstructionBounds cells L source i) :
    ∀ a, cells ≤ a → (i.exec pc source).2 a = 0 := by
  cases i <;> simp only [InstructionBounds] at hi
  case const d z => exact source_range_update source cells d z hs hi.1
  case add d a b => exact source_range_update source cells d _ hs hi.1
  case sub d a b => exact source_range_update source cells d _ hs hi.1
  case mul d a b => exact source_range_update source cells d _ hs hi.1
  case ediv d a b => exact source_range_update source cells d _ hs hi.1
  case emod d a b => exact source_range_update source cells d _ hs hi.1
  case load d a => exact source_range_update source cells d _ hs hi.1
  case store a v => exact source_range_update source cells _ _ hs hi.2.2.1
  case jmpPos a t => exact hs
  case randBit d => exact hs
  case halt => exact hs

theorem source_step_range (P : SourceProgram) (source target : Source.Configuration)
    (cells L : ℕ) (hs : ∀ a, cells ≤ a → source.mem a = 0)
    (hi : source.halted = false → ∀ i, P[source.pc]? = some i →
      InstructionBounds cells L source.mem i)
    (ht : target ∈ (Source.step P source).support) :
    ∀ a, cells ≤ a → target.mem a = 0 := by
  unfold Source.step at ht
  split at ht
  · have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst target
    exact hs
  · rename_i hh
    have hfalse : source.halted = false := by simpa using hh
    split at ht
    · have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst target
      exact hs
    · have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst target
      exact hs
    · rename_i d hd
      obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact source_range_update source.mem cells d _ hs (hi hfalse _ hd)
    · rename_i i hhalt hrand hlookup
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst target
      exact instruction_exec_range i source.mem source.pc cells L hs (hi hfalse i hlookup)

theorem SourceBounds.prefix_range {P : SourceProgram} {initial : Source.Configuration}
    {steps cells L : ℕ} (h : SourceBounds P initial steps cells L)
    (k : ℕ) (hk : k ≤ steps) (source : Source.Configuration)
    (hs : source ∈ (Source.run P k initial).support) :
    ∀ a, cells ≤ a → source.mem a = 0 := by
  induction k generalizing source with
  | zero =>
    have he := (PMF.mem_support_pure_iff _ _).mp hs
    subst source
    exact h.initial_range
  | succ k ih =>
    rw [Source.run_succ_right] at hs
    obtain ⟨middle, hm, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact source_step_range P middle source cells L (ih (by omega) middle hm)
      (h.instruction k (by omega) middle hm) hs

/-- Existing source-algorithm range/width proofs transfer through the proved
normalization law. The consumer need not reprove them for the auxiliary source
configuration type. -/
theorem SourceBounds.ofAlgorithm (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L : ℕ) (hinitial : ∀ a, cells ≤ a → initial.mem a = 0)
    (hb : ∀ k < steps, ∀ source ∈ (Algorithm.run P k initial).support,
      source.halted = false → ∀ i, P[source.pc]? = some i →
        InstructionBounds cells L source.mem i) :
    SourceBounds P (Source.normalize P initial) steps cells L := by
  refine ⟨Nat.min_le_left _ _, hinitial, ?_⟩
  intro k hk source hs ha i hi
  rw [← Source.run_law] at hs
  obtain ⟨original, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hp : min P.length original.pc = original.pc := by
    apply Nat.min_eq_right
    change min P.length original.pc < P.length at hlt
    omega
  apply hb k hk original ho ha i
  simpa only [Source.normalize, hp] using hi

theorem source_halted_of_algorithm (P : SourceProgram) (initial : Algorithm.State) (steps : ℕ)
    (hh : ∀ source ∈ (Algorithm.run P steps initial).support, source.halted = true) :
    ∀ source ∈ (Source.run P steps (Source.normalize P initial)).support,
      source.halted = true := by
  intro source hs
  rw [← Source.run_law] at hs
  obtain ⟨original, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact hh original ho

theorem frontier_step_bound (initialDigits k L frontier finish : ℕ)
    (hf : frontier ≤ initialDigits + k * allocationAllowance L)
    (hfinish : finish ≤ frontier + allocationAllowance L) :
    finish ≤ initialDigits + (k + 1) * allocationAllowance L := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem arena_frontier (cells initialDigits steps L k frontier : ℕ) (hk : k ≤ steps)
    (hf : frontier ≤ initialDigits + k * allocationAllowance L) :
    3 * frontier ≤ arenaCapacity cells initialDigits steps L := by
  have hm := Nat.mul_le_mul_right (allocationAllowance L) hk
  exact (Nat.mul_le_mul_left 3 (by omega :
    frontier ≤ initialDigits + steps * allocationAllowance L)).trans (denseCapacity_digits ..)

-- Reducing the fixed list of 545 real register-clear instructions needs depth.
set_option maxRecDepth 4000 in
theorem instruction_size_positive (i : SourceInstr) : 0 < size i := by
  have hclear : 0 < clearPrivate.size := by decide
  cases i <;> simp only [size, instruction, Body.seq]
  all_goals first | omega | decide

theorem source_length_le_compiled (P : SourceProgram) : P.length < (program P).length := by
  have h : P.length ≤ (P.map size).sum := by
    induction P with
    | nil => simp
    | cons i rest ih =>
      have hp := instruction_size_positive i
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [program_length, label_length]
  omega

theorem source_pc_word (P : SourceProgram) (capacity pc w : ℕ)
    (hw : requiredWidth (program P) capacity ≤ w) (hp : pc ≤ P.length) : pc < 2 ^ w :=
  hp.trans_lt ((source_length_le_compiled P).trans (code_fits _ _ hw))

/-- The complete arena, including its dense descriptor prefix, retains one
source exponential factor. Its fixed-layout bound is an explicit premise. -/
theorem arenaCapacity_exponential (cells initialDigits steps L n X C D E d e f : ℕ)
    (hX : 1 ≤ X)
    (hfixed : ar 751 + 1 + 3 * (tableBase + 4 * cells + initialDigits) + 1 ≤
      E * 3 ^ n * X ^ f)
    (hsteps : steps ≤ C * 3 ^ n * X ^ d)
    (hlocal : allocationAllowance L ≤ D * X ^ e) :
    arenaCapacity cells initialDigits steps L ≤
      (E + 3 * C * D) * 3 ^ n * X ^ (d + e + f) :=
  denseCapacity_exponential _ _ _ _ _ _ n X C D E d e f hX hfixed hsteps hlocal

/-- The chosen physical word size depends logarithmically on the dense arena
and code addresses. Source magnitudes remain multiword values. -/
theorem arena_requiredWidth (P : SourceProgram)
    (cells initialDigits steps L C degree n inputLength : ℕ)
    (h : arenaCapacity cells initialDigits steps L + (program P).length +
      directLimit (program P) + 2 ≤ Algorithm.exponentialPolyBound C degree n inputLength) :
    requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤
      Nat.size C + 2 * n + degree * Nat.size (n + inputLength + 1) + 2 :=
  requiredWidth_exponential _ _ C degree n inputLength h

end Compiler
end LinftySVP.WordRAM
