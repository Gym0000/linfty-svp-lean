import LinftySVP.WordRAM.SignedCompile
import LinftySVP.WordRAM.Calls

/-! # Oracle-free code generation for the closed multiword kernels -/

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def Plain (b : Block) : Prop := ∀ p q, (b.code p q).OracleFree

@[simp] theorem plain_seq (a b : Block) (ha : Plain a) (hb : Plain b) : Plain (a ⋙ b) := by
  intro p q i hi r
  rcases List.mem_append.mp hi with hi | hi
  · exact ha _ _ i hi r
  · exact hb _ _ i hi r

@[simp] theorem plain_raw (is : Program) (hdet : is.Deterministic) (hi : is.OracleFree) :
    Plain (raw is hdet) := by
  intro p q i h r
  rcases List.mem_append.mp h with h | h
  · exact hi i h r
  · simp only [List.mem_singleton] at h
    subst i
    simp

@[simp] theorem plain_branch (r : ℕ) (yes no : Block) (hy : Plain yes) (hn : Plain no) :
    Plain (branch r yes no) := by
  intro p q i hi a
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp
    · exact hy _ _ i hi a
  · exact hn _ _ i hi a

@[simp] theorem plain_loop (test body : Block) (r : ℕ) (ht : Plain test) (hb : Plain body) :
    Plain (loop test body r) := by
  intro p q i hi a
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact ht _ _ i hi a
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp
  · exact hb _ _ i hi a

@[simp] theorem plain_set (d v : ℕ) : Plain (set d v) := by
  apply plain_raw
  simp [Program.OracleFree]
@[simp] theorem plain_mov (d a : ℕ) : Plain (mov d a) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_inc (d : ℕ) : Plain (inc d) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_dec (d : ℕ) : Plain (dec d) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_add (d a b : ℕ) : Plain (add d a b) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_sub (d a b : ℕ) : Plain (sub d a b) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_mul (d a b : ℕ) : Plain (mul d a b) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_less (d a b : ℕ) : Plain (less d a b) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_load (d p lane : ℕ) : Plain (load d p lane) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_store (p lane v : ℕ) : Plain (store p lane v) := by apply plain_raw; simp [Program.OracleFree]
@[simp] theorem plain_assign (d s : ℕ) : Plain (assign d s) := by simp [assign]
macro "basic_plain" : tactic => `(tactic|
  repeat' first
  | apply plain_seq
  | apply plain_loop
  | apply plain_branch
  | exact plain_set _ _
  | exact plain_mov _ _
  | exact plain_inc _
  | exact plain_dec _
  | exact plain_add _ _ _
  | exact plain_sub _ _ _
  | exact plain_mul _ _ _
  | exact plain_less _ _ _
  | exact plain_load _ _ _
  | exact plain_store _ _ _
  | exact plain_assign _ _
  | (apply plain_raw; simp [Program.OracleFree])
  | assumption)

@[simp] theorem plain_literal (s n : ℕ) : Plain (literal s n) := by
  have hfold (bs : List Bool) : Plain (bs.foldr (fun b rest =>
      set 300 (if b then 1 else 0) ⋙ store 112 1 300 ⋙ inc 112 ⋙ rest)
      (raw [] (by simp [Program.Deterministic]))) := by
    induction bs with
    | nil => apply plain_raw; simp [Program.OracleFree]
    | cons b bs ih => simp only [List.foldr]; basic_plain
  exact plain_seq _ _ (plain_mov _ _) (plain_seq _ _ (plain_set _ _) (hfold n.bits))

@[simp] theorem plain_addSub (s : Bool) (x y z : ℕ) : Plain (addSub s x y z) := by
  cases s <;> unfold addSub <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | basic_plain | exact plain_maxLength _ _ _ | exact plain_allocate _ _ | exact plain_getDigit _ _ _ | exact plain_normalize _
@[simp] theorem plain_product (x y z : ℕ) : Plain (product x y z) := by
  unfold product
  repeat' first | basic_plain | exact plain_allocate _ _ | exact plain_getDigit _ _ _ | exact plain_normalize _ | exact plain_zeroFill _
@[simp] theorem plain_quotientRemainder (r : Bool) (x y z : ℕ) : Plain (quotientRemainder r x y z) := by
  cases r <;> unfold quotientRemainder <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | basic_plain | exact plain_allocate _ _ | exact plain_getDigit _ _ _ | exact plain_normalize _ | exact plain_zeroFill _ | exact plain_literal _ _ | exact plain_compare _ _ | exact plain_shiftIn _ _ _ | exact plain_addSub _ _ _ _

@[simp] theorem plain_decode (slot destination : ℕ) : Plain (decode slot destination) := by
  unfold decode
  basic_plain

@[simp] theorem plain_operation (op : Multiword.Operation) : Plain op.block := by
  cases op <;> simp [Multiword.Operation.block]

@[simp] theorem plain_expression (e : Multiword.Expr) (S d : ℕ) : Plain (e.code S d) := by
  induction e generalizing d with
  | input i => simp [Multiword.Expr.code]
  | literal n => exact plain_literal _ _
  | binary op a b iha ihb =>
    unfold Multiword.Expr.code
    basic_plain
    all_goals first | exact plain_operation _ | exact iha _ | exact ihb _

@[simp] theorem plain_signed_operation (op : Signed.Operation) : Plain op.block := by
  unfold Signed.Operation.block
  basic_plain
  all_goals exact plain_expression _ _ _

def Body.ofBlock (b : Block) (hb : Plain b) : Body where
  size := b.length
  code := b.code
  sized := b.sized
  oracleFree := hb

end LinftySVP.WordRAM
