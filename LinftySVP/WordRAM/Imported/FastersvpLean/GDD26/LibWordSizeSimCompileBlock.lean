import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticSubtract
import FastersvpLean.GDD26.EncodingLemmas
import FastersvpLean.GDD26.ComposeBase
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticDenLcmGCDLayout
import FastersvpLean.GDD26.ComposeEpilogue

/-! Fixed finite control-flow blocks for the exact-width compiler. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine

structure Block where
  length : ℕ
  code : ℕ → ℕ → Program
  sized : ∀ p q, (code p q).length = length
  deterministic : ∀ p q, (code p q).Deterministic

namespace Block
def seq (a b : Block) : Block where
  length := a.length + b.length
  code p q := a.code p (p + a.length) ++ b.code (p + a.length) q
  sized p q := by simp [a.sized, b.sized]
  deterministic p q := by
    intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · exact a.deterministic _ _ i hi d
    · exact b.deterministic _ _ i hi d
infixr:65 " ⋙ " => seq

def raw (is : Program) (h : is.Deterministic) : Block where
  length := is.length + 1
  code _ q := is ++ [.jnz oneReg q]
  sized _ _ := by simp
  deterministic _ _ := by
    intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · exact h i hi d
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst i
      simp

def jump (target : ℕ) : Block where
  length := 1
  code _ _ := [.jnz oneReg target]
  sized _ _ := rfl
  deterministic _ _ := by simp [Program.Deterministic]

def branch (r : ℕ) (yes no : Block) : Block where
  length := 2 + yes.length + no.length
  code p q := [.jnz r (p + 2), .jnz oneReg (p + 2 + yes.length)] ++
    yes.code (p + 2) q ++ no.code (p + 2 + yes.length) q
  sized p q := by simp [yes.sized, no.sized]; omega
  deterministic p q := by
    intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp
      · exact yes.deterministic _ _ i hi d
    · exact no.deterministic _ _ i hi d

def loop (test body : Block) (r : ℕ) : Block where
  length := test.length + 2 + body.length
  code p q := test.code p (p + test.length) ++
    [.jnz r (p + test.length + 2), .jnz oneReg q] ++
    body.code (p + test.length + 2) p
  sized p q := by simp [test.sized, body.sized]; omega
  deterministic p q := by
    intro i hi d
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact test.deterministic _ _ i hi d
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp
    · exact body.deterministic _ _ i hi d
end Block
open Block

def set (d v : ℕ) : Block := raw [.const (ar d) v] (by simp [Program.Deterministic])
def mov (d a : ℕ) : Block := raw [.load (ar d) (ar d) 0 (ar a)]
  (by simp [Program.Deterministic])
def inc (d : ℕ) : Block := raw [.add (ar d) (ar d) oneReg]
  (by simp [Program.Deterministic])
def dec (d : ℕ) : Block := raw [.sub (ar d) (ar d) oneReg]
  (by simp [Program.Deterministic])
def add (d a b : ℕ) : Block := raw [.add (ar d) (ar a) (ar b)]
  (by simp [Program.Deterministic])
def sub (d a b : ℕ) : Block := raw [.sub (ar d) (ar a) (ar b)]
  (by simp [Program.Deterministic])
def mul (d a b : ℕ) : Block := raw [.mul (ar d) (ar a) (ar b)]
  (by simp [Program.Deterministic])
def less (d a b : ℕ) : Block := raw [.lt (ar d) (ar a) (ar b)]
  (by simp [Program.Deterministic])
def load (d p lane : ℕ) : Block := raw [.load (ar d) (ar p) 3 lane]
  (by simp [Program.Deterministic])
def store (p lane v : ℕ) : Block := raw [.store (ar p) 3 lane (ar v)]
  (by simp [Program.Deterministic])

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
