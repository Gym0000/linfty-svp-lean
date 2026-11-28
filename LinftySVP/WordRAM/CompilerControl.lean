import LinftySVP.WordRAM.CompilerBackend
import LinftySVP.WordRAM.CompilerLink

/-! Static control-flow closure of the emitted instruction table. -/

namespace LinftySVP.WordRAM.Compiler.Control

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def Target (limit : ℕ) : Instr → Prop
  | .jnz _ t => t < limit
  | _ => True

def Closed (b : Block) : Prop := ∀ p q limit, p + b.length < limit → q < limit →
  ∀ i ∈ b.code p q, Target limit i

theorem closed_seq (a b : Block) (ha : Closed a) (hb : Closed b) : Closed (a ⋙ b) := by
  intro p q limit hp hq i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact ha p (p + a.length) limit (by dsimp [Block.seq] at hp; omega)
      (by dsimp [Block.seq] at hp; omega) i hi
  · exact hb (p + a.length) q limit (by dsimp [Block.seq] at hp; omega) hq i hi

theorem closed_raw (is : Program) (hd : is.Deterministic)
    (h : ∀ i ∈ is, ∀ limit, Target limit i) : Closed (raw is hd) := by
  intro p q limit hp hq i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact h i hi limit
  · have he := List.mem_singleton.mp hi
    subst i
    exact hq

theorem closed_branch (r : ℕ) (yes no : Block) (hy : Closed yes) (hn : Closed no) :
    Closed (branch r yes no) := by
  intro p q limit hp hq i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      all_goals dsimp [Target]; dsimp [branch] at hp; omega
    · exact hy (p + 2) q limit (by dsimp [branch] at hp; omega) hq i hi
  · exact hn (p + 2 + yes.length) q limit (by dsimp [branch] at hp; omega) hq i hi

theorem closed_loop (test body : Block) (r : ℕ) (ht : Closed test) (hb : Closed body) :
    Closed (loop test body r) := by
  intro p q limit hp hq i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact ht p (p + test.length) limit (by dsimp [loop] at hp; omega)
        (by dsimp [loop] at hp; omega) i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · dsimp [Target]; dsimp [loop] at hp; omega
      · exact hq
  · exact hb (p + test.length + 2) p limit (by dsimp [loop] at hp; omega)
      (by dsimp [loop] at hp; omega) i hi

theorem closed_set (d v : ℕ) : Closed (set d v) := by
  apply closed_raw
  simp [Target]
theorem closed_mov (d a : ℕ) : Closed (mov d a) := by apply closed_raw; simp [Target]
theorem closed_inc (d : ℕ) : Closed (inc d) := by apply closed_raw; simp [Target]
theorem closed_dec (d : ℕ) : Closed (dec d) := by apply closed_raw; simp [Target]
theorem closed_add (d a b : ℕ) : Closed (add d a b) := by apply closed_raw; simp [Target]
theorem closed_sub (d a b : ℕ) : Closed (sub d a b) := by apply closed_raw; simp [Target]
theorem closed_mul (d a b : ℕ) : Closed (mul d a b) := by apply closed_raw; simp [Target]
theorem closed_less (d a b : ℕ) : Closed (less d a b) := by apply closed_raw; simp [Target]
theorem closed_load (d p lane : ℕ) : Closed (load d p lane) := by apply closed_raw; simp [Target]
theorem closed_store (p lane v : ℕ) : Closed (store p lane v) := by apply closed_raw; simp [Target]
theorem closed_assign (d s : ℕ) : Closed (assign d s) := by
  unfold assign
  exact closed_seq _ _ (closed_mov _ _) (closed_mov _ _)

macro "basic_control" : tactic => `(tactic|
  repeat' first
  | apply closed_seq
  | apply closed_loop
  | apply closed_branch
  | exact closed_set _ _
  | exact closed_mov _ _
  | exact closed_inc _
  | exact closed_dec _
  | exact closed_add _ _ _
  | exact closed_sub _ _ _
  | exact closed_mul _ _ _
  | exact closed_less _ _ _
  | exact closed_load _ _ _
  | exact closed_store _ _ _
  | exact closed_assign _ _
  | (apply closed_raw; simp [Target])
  | assumption)

theorem closed_literal (s n : ℕ) : Closed (literal s n) := by
  have hfold (bs : List Bool) : Closed (bs.foldr (fun b rest =>
      set 300 (if b then 1 else 0) ⋙ store 112 1 300 ⋙ inc 112 ⋙ rest)
      (raw [] (by simp [Program.Deterministic]))) := by
    induction bs with
    | nil => apply closed_raw; simp [Target]
    | cons b bs ih => simp only [List.foldr]; basic_control
  exact closed_seq _ _ (closed_mov _ _) (closed_seq _ _ (closed_set _ _) (hfold n.bits))

theorem closed_addSub (s : Bool) (x y z : ℕ) : Closed (addSub s x y z) := by
  cases s <;> unfold addSub <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | basic_control | exact closed_maxLength _ _ _ | exact closed_allocate _ _ | exact closed_getDigit _ _ _ | exact closed_normalize _
theorem closed_product (x y z : ℕ) : Closed (product x y z) := by
  unfold product
  repeat' first | basic_control | exact closed_maxLength _ _ _ | exact closed_allocate _ _ | exact closed_getDigit _ _ _ | exact closed_normalize _ | exact closed_zeroFill _
theorem closed_quotientRemainder (r : Bool) (x y z : ℕ) : Closed (quotientRemainder r x y z) := by
  cases r <;> unfold quotientRemainder <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | basic_control | exact closed_maxLength _ _ _ | exact closed_allocate _ _ | exact closed_getDigit _ _ _ | exact closed_normalize _ | exact closed_zeroFill _ | exact closed_literal _ _ | exact closed_compare _ _ | exact closed_shiftIn _ _ _ | exact closed_addSub _ _ _ _
theorem closed_decode (slot destination : ℕ) : Closed (decode slot destination) := by
  unfold decode
  basic_control
theorem closed_operation (op : Multiword.Operation) : Closed op.block := by
  cases op with
  | add => exact closed_addSub false 0 1 2
  | sub => exact closed_addSub true 0 1 2
  | mul => exact closed_product 0 1 2
  | div => exact closed_quotientRemainder false 0 1 2
  | mod => exact closed_quotientRemainder true 0 1 2
theorem closed_expression (e : Multiword.Expr) (S d : ℕ) : Closed (e.code S d) := by
  induction e generalizing d with
  | input i => exact closed_assign _ _
  | literal n => exact closed_literal _ _
  | binary op a b iha ihb =>
    unfold Multiword.Expr.code
    basic_control
    all_goals first | exact closed_operation _ | exact iha _ | exact ihb _
theorem closed_signed (op : Signed.Operation) : Closed op.block := by
  unfold Signed.Operation.block
  basic_control
  all_goals exact closed_expression _ _ _

def BodyClosed (b : Body) : Prop := ∀ p q limit, p + b.size < limit → q < limit →
  ∀ i ∈ b.code p q, Target limit i

theorem body_seq (a b : Body) (ha : BodyClosed a) (hb : BodyClosed b) :
    BodyClosed (a.seq b) := by
  intro p q limit hp hq i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact ha p (p + a.size) limit (by dsimp [Body.seq] at hp; omega)
      (by dsimp [Body.seq] at hp; omega) i hi
  · exact hb (p + a.size) q limit (by dsimp [Body.seq] at hp; omega) hq i hi

theorem body_block (b : Block) (h : Plain b) (hc : Closed b) : BodyClosed (Body.ofBlock b h) := hc

theorem body_set (r value : ℕ) : BodyClosed (setNative r value) := closed_set r value

theorem body_get (native positive negative : ℕ) : BodyClosed (get native positive negative) := by
  apply body_block
  apply closed_raw
  simp [Memory.loadCode, Target]

theorem body_put (native positive negative : ℕ) : BodyClosed (put native positive negative) := by
  apply body_block
  apply closed_raw
  simp [Memory.storeCode, Target]

theorem body_decode : BodyClosed addressDecode := closed_decode 0 pointer

theorem body_signed (op : Signed.Operation) : BodyClosed op.body := closed_signed op

macro "body_control" : tactic => `(tactic|
  repeat' first
  | apply body_seq
  | exact body_set _ _
  | exact body_get _ _ _
  | exact body_put _ _ _
  | exact body_decode
  | exact body_signed _
  | (apply body_block; exact closed_literal _ _)
  | assumption)

theorem body_binary (op : Signed.Operation) (d a b : ℕ) : BodyClosed (binary op d a b) := by
  unfold binary
  body_control

theorem body_constant (d : ℕ) (z : ℤ) : BodyClosed (constant d z) := by
  exact body_seq _ _ (closed_literal 0 z.toNat)
    (body_seq _ _ (closed_literal 1 (-z).toNat)
      (body_seq _ _ (body_set pointer d) (body_put pointer 0 1)))

theorem body_indirectLoad (d a : ℕ) : BodyClosed (indirectLoad d a) := by
  unfold indirectLoad
  body_control

theorem body_indirectStore (a v : ℕ) : BodyClosed (indirectStore a v) := by
  unfold indirectStore
  body_control

theorem body_random (d : ℕ) : BodyClosed (randomBit d) := by
  unfold randomBit
  apply body_seq
  · intro p q limit hp hq i hi
    simp only [Body.fairBit, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · trivial
    · exact hq
  · body_control
    exact closed_mov _ _

theorem body_clear : BodyClosed clearPrivate := by
  have h (rs : List ℕ) : BodyClosed (resetBody rs) := by
    induction rs with
    | nil =>
      apply body_block
      apply closed_raw
      simp [Target]
    | cons r rs ih => exact body_seq _ _ (body_set r 0) ih
  exact h privateRegisters

theorem label_le (P : SourceProgram) (pc : ℕ) : label P pc ≤ label P P.length := by
  have hh : label P pc + ((P.drop pc).map size).sum = label P P.length := by
    rw [label_length]
    dsimp only [label]
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

theorem body_jump (condition target next targetLabel nextLabel p q limit : ℕ)
    (hp : p + (jumpBody condition target next targetLabel nextLabel).size < limit)
    (hq : q < limit) (ht : targetLabel < limit) (hn : nextLabel < limit) :
    ∀ i ∈ (jumpBody condition target next targetLabel nextLabel).code p q, Target limit i := by
  intro i hi
  change i ∈ [.const (ar pointer) condition, .jnz oneReg (p + 2),
    .load (ar (ptr 0)) (ar pointer) 12 (3 * tableBase),
    .load (ar (len 0)) (ar pointer) 12 (3 * tableBase + 3),
    .load (ar (ptr 1)) (ar pointer) 12 (3 * tableBase + 6),
    .load (ar (len 1)) (ar pointer) 12 (3 * tableBase + 9), .jnz oneReg (p + 7),
    .jnz (ar (len 0)) (p + 9), .jnz oneReg (p + 12),
    .const (ar sourcePC) target, .jnz oneReg (p + 11), .jnz oneReg targetLabel,
    .const (ar sourcePC) next, .jnz oneReg (p + 14), .jnz oneReg nextLabel] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals dsimp [Target]
  all_goals first | trivial | exact ht | exact hn | (rw [jumpBody_size] at hp; omega)

theorem instruction_targets (P : SourceProgram) (pc : ℕ) (i : SourceInstr)
    (hi : P[pc]? = some i) :
    ∀ j ∈ ((instruction i (pc + 1) (min P.length (sourceTarget i))
      (label P (sourceTarget i)) (label P (pc + 1))).code (label P pc) (label P (pc + 1))),
      Target (program P).length j := by
  have hend : label P pc + (instruction i (pc + 1) (min P.length (sourceTarget i))
      (label P (sourceTarget i)) (label P (pc + 1))).size < (program P).length := by
    rw [instruction_end P pc i hi, program_length]
    exact Nat.lt_succ_of_le (label_le P _)
  have hnext : label P (pc + 1) < (program P).length := by
    rw [program_length]; exact Nat.lt_succ_of_le (label_le P _)
  cases i with
  | halt => intro j hj; have he := List.mem_singleton.mp hj; subst j; trivial
  | const d z =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_constant d z) (body_set _ _))
      _ _ _ hend hnext
  | add d a b =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_binary .add d a b) (body_set _ _))
      _ _ _ hend hnext
  | sub d a b =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_binary .sub d a b) (body_set _ _))
      _ _ _ hend hnext
  | mul d a b =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_binary .mul d a b) (body_set _ _))
      _ _ _ hend hnext
  | ediv d a b =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_binary .ediv d a b) (body_set _ _))
      _ _ _ hend hnext
  | emod d a b =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_binary .emod d a b) (body_set _ _))
      _ _ _ hend hnext
  | load d a =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_indirectLoad d a) (body_set _ _))
      _ _ _ hend hnext
  | store a v =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_indirectStore a v) (body_set _ _))
      _ _ _ hend hnext
  | randBit d =>
    exact body_seq _ _ body_clear (body_seq _ _ (body_random d) (body_set _ _))
      _ _ _ hend hnext
  | jmpPos a t =>
    intro j hj
    change j ∈ clearPrivate.code (label P pc) (label P pc + clearPrivate.size) ++
      (jumpBody a _ _ _ _).code (label P pc + clearPrivate.size) (label P (pc + 1)) at hj
    rcases List.mem_append.mp hj with hj | hj
    · exact body_clear _ _ _ (by dsimp [instruction, Body.seq] at hend; omega)
        (by dsimp [instruction, Body.seq] at hend; omega) j hj
    · apply body_jump a _ _ _ _ _ _ _ ?_ hnext ?_ hnext j hj
      · change label P pc + (clearPrivate.size + (jumpBody a _ _ _ _).size) < _ at hend
        omega
      · rw [program_length]; exact Nat.lt_succ_of_le (label_le P _)

theorem blocks_targets (P is : SourceProgram) (pc : ℕ) (hs : P.drop pc = is) :
    ∀ j ∈ blocks P pc is, Target (program P).length j := by
  induction is generalizing pc with
  | nil => simp [blocks]
  | cons i is ih =>
    have hi : P[pc]? = some i := by
      have he := congrArg (fun xs : SourceProgram => xs[0]?) hs
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using he
    have htail : P.drop (pc + 1) = is := by
      have he := congrArg (fun xs : SourceProgram => xs.drop 1) hs
      simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using he
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact instruction_targets P pc i hi j hj
    · exact ih (pc + 1) htail j hj

theorem program_targets (P : SourceProgram) : ∀ i ∈ program P, Target (program P).length i := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact blocks_targets P P 0 (by simp) i hi
  · have he := List.mem_singleton.mp hi
    subst i
    trivial

end LinftySVP.WordRAM.Compiler.Control
