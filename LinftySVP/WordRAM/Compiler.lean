import LinftySVP.WordRAM.DataOperations
import LinftySVP.WordRAM.Procedures

/-! # Fixed code generation from the public integer RAM

Virtual data occupies the dense lane-zero descriptor table, magnitudes lane
one and all compiler registers lane two. The source PC is an actual private
native word. Source indirect addresses are decoded from the positive part,
matching `Int.toNat` even for negative source pointers.

This file defines the shared dispatcher. The companion modules prove local
arithmetic, literal, memory, jump and random-bit implementations. The dispatcher
definition itself does not assert a whole-program compiler theorem.
-/

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

abbrev SourceInstr := Algorithm.Instr
abbrev SourceProgram := Algorithm.Program

def sourcePC : ℕ := 345
def pointer : ℕ := 350
def secondPointer : ℕ := 351
def coinRegister : ℕ := 347

def asBody (b : Block) (h : Plain b) : Body := Body.ofBlock b h

def tableBase : ℕ := 1

def get (native positive negative : ℕ) : Body := Memory.loadBody tableBase native positive negative
def put (native positive negative : ℕ) : Body := Memory.storeBody tableBase native positive negative
def setNative (r value : ℕ) : Body := asBody (set r value) (plain_set r value)
def addressDecode : Body := Address.body 0 pointer

def binary (op : Signed.Operation) (destination left right : ℕ) : Body :=
  (setNative pointer left).seq
    ((get pointer op.sourceBase (op.sourceBase + 1)).seq
      ((setNative pointer right).seq
        ((get pointer (op.sourceBase + 2) (op.sourceBase + 3)).seq
          (op.body.seq ((setNative pointer destination).seq (put pointer op.saved 2))))))

def constant (destination : ℕ) (value : ℤ) : Body :=
  (asBody (literal 0 value.toNat) (plain_literal 0 value.toNat)).seq
    ((asBody (literal 1 (-value).toNat) (plain_literal 1 (-value).toNat)).seq
      ((setNative pointer destination).seq (put pointer 0 1)))

def indirectLoad (destination address : ℕ) : Body :=
  (setNative pointer address).seq ((get pointer 0 1).seq
    (addressDecode.seq ((get pointer 0 1).seq
      ((setNative pointer destination).seq (put pointer 0 1)))))

def indirectStore (address value : ℕ) : Body :=
  (setNative pointer address).seq ((get pointer 0 1).seq
    (addressDecode.seq ((setNative secondPointer value).seq
      ((get secondPointer 0 1).seq (put pointer 0 1)))))

private theorem plain_jump (target : ℕ) : Plain (jump target) := by
  intro p q
  simp [jump, Program.OracleFree]

def jumpBody (condition target next targetLabel nextLabel : ℕ) : Body :=
  (setNative pointer condition).seq ((get pointer 0 1).seq
    (asBody (branch (ar (len 0))
      (set sourcePC target ⋙ jump targetLabel)
      (set sourcePC next ⋙ jump nextLabel))
      (plain_branch _ _ _
        (plain_seq _ _ (plain_set _ _) (plain_jump _))
        (plain_seq _ _ (plain_set _ _) (plain_jump _)))))

/-- Magnitude digit zero is permanently one. A random bit selects a length
zero or one descriptor, so both results are canonical without allocating or
converting the whole sampled value into a native arithmetic operand. -/
def randomBit (destination : ℕ) : Body :=
  (Body.fairBit (ar coinRegister)).seq
    ((setNative (ptr 0) 0).seq
      ((asBody (mov (len 0) coinRegister) (plain_mov _ _)).seq
        ((setNative (ptr 1) 0).seq ((setNative (len 1) 0).seq
          ((setNative pointer destination).seq (put pointer 0 1))))))

def haltBody : Body := Body.atom .halt (by intro a; simp)

def payload (i : SourceInstr) (next target targetLabel nextLabel : ℕ) : Body :=
  match i with
  | .const d z => constant d z
  | .add d a b => binary .add d a b
  | .sub d a b => binary .sub d a b
  | .mul d a b => binary .mul d a b
  | .ediv d a b => binary .ediv d a b
  | .emod d a b => binary .emod d a b
  | .load d a => indirectLoad d a
  | .store a v => indirectStore a v
  | .jmpPos a _ => jumpBody a target next targetLabel nextLabel
  | .randBit d => randomBit d
  | .halt => haltBody

/-- Explicit private-register clearing makes successive arithmetic opcodes
independent of one another's descriptor-stack depth. The source PC and native
pointer/coin words are retained. Every clear is a real charged instruction. -/
def privateRegisters : List ℕ :=
  ((List.range 145).map (· + 200)) ++ ((List.range 400).map (· + 352))

def clearPrivate : Body := privateRegisters.foldr
  (fun register rest => (setNative register 0).seq rest)
  (asBody (raw [] (by simp [Program.Deterministic])) (by apply plain_raw; simp [Program.OracleFree]))

def instruction (i : SourceInstr) (next target targetLabel nextLabel : ℕ) : Body :=
  match i with
  | .halt => haltBody
  | .jmpPos _ _ => clearPrivate.seq (payload i next target targetLabel nextLabel)
  | _ => clearPrivate.seq ((payload i next target targetLabel nextLabel).seq (setNative sourcePC next))

def sourceTarget : SourceInstr → ℕ
  | .jmpPos _ target => target
  | _ => 0

def size (i : SourceInstr) : ℕ := (instruction i 0 0 0 0).size

theorem setNative_size (r value : ℕ) : (setNative r value).size = 2 := rfl

theorem jumpBody_size (a target next targetLabel nextLabel : ℕ) :
    (jumpBody a target next targetLabel nextLabel).size = 15 := rfl

theorem instruction_size (i : SourceInstr) (next target targetLabel nextLabel : ℕ) :
    (instruction i next target targetLabel nextLabel).size = size i := by
  cases i <;> simp only [size, instruction, payload, Body.seq, setNative_size, jumpBody_size]

def label (P : SourceProgram) (pc : ℕ) : ℕ := ((P.take pc).map size).sum

def blocks (P : SourceProgram) : ℕ → SourceProgram → Program
  | _, [] => []
  | pc, i :: is =>
      (instruction i (pc + 1) (min P.length (sourceTarget i))
        (label P (sourceTarget i)) (label P (pc + 1))).code
          (label P pc) (label P (pc + 1)) ++ blocks P (pc + 1) is

def program (P : SourceProgram) : Program := blocks P 0 P ++ [.halt]

theorem blocks_oracleFree (P is : SourceProgram) (pc : ℕ) : (blocks P pc is).OracleFree := by
  induction is generalizing pc with
  | nil => simp [blocks, Program.OracleFree]
  | cons i is ih =>
    intro j hj a
    rcases List.mem_append.mp hj with hj | hj
    · exact (instruction i _ _ _ _).oracleFree _ _ j hj a
    · exact ih _ j hj a

theorem program_oracleFree (P : SourceProgram) : (program P).OracleFree := by
  intro i hi a
  rcases List.mem_append.mp hi with hi | hi
  · exact blocks_oracleFree P P 0 i hi a
  · simp only [List.mem_singleton] at hi
    subst i
    simp

end LinftySVP.WordRAM.Compiler
