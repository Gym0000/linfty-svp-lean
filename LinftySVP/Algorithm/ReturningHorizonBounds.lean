import LinftySVP.Algorithm.LinkedSourceBounds

/-! A final returning callee can use its existing standalone dense contract
for every caller horizon.  The proof relocates the actual structured text and
erases only ghost time/peak counters.  It does not identify fuel with a real
return count or strengthen a trusted returning interface. -/
noncomputable section
set_option Elab.async false
namespace LinftySVP.Algorithm.ReturningHorizonBounds
open Structured

def relocate (base : ℕ) : Instr → Instr
  | .jmpPos a target => .jmpPos a (base + target)
  | i => i

theorem fragment_relocate (control : ℕ) (code : Stmt) (base entry : ℕ) :
    fragment control code (base + entry) =
      (fragment control code entry).map (relocate base) := by
  induction code generalizing entry with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb =>
      simp only [fragment_seq, List.map_append, Nat.add_assoc, ha, hb]
  | ifPos r a b ha hb =>
      simp only [fragment_ifPos, List.map_append, List.map_cons, List.map_nil,
        relocate, Nat.add_assoc, ha, hb]
  | whilePos r b hb =>
      simp only [fragment_whilePos, List.map_append, List.map_cons, List.map_nil,
        relocate, Nat.add_assoc, hb]

def JumpRange (lo hi : ℕ) : Instr → Prop
  | .jmpPos _ target => lo ≤ target ∧ target ≤ hi
  | _ => True

theorem fragment_jumps (control : ℕ) (code : Stmt) (entry : ℕ)
    (i : Instr) (hi : i ∈ fragment control code entry) :
    JumpRange entry (entry + code.size) i := by
  induction code generalizing entry with
  | skip => simp [fragment, locations] at hi
  | atom op =>
      have hi : i = op.instruction := by simpa [fragment, locations, Event.instruction] using hi
      subst i
      cases op <;> trivial
  | seq a b ha hb =>
      simp only [fragment_seq, List.mem_append] at hi
      rcases hi with hi | hi
      · have h := ha entry hi
        cases i <;> simp only [JumpRange] at h ⊢
        all_goals first | trivial | (dsimp [Stmt.size]; omega)
      · have h := hb (entry + a.size) hi
        cases i <;> simp only [JumpRange] at h ⊢
        all_goals first | trivial | (dsimp [Stmt.size]; omega)
  | ifPos r a b ha hb =>
      simp only [fragment_ifPos, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
      · dsimp [JumpRange, Stmt.size]; omega
      · have h := hb (entry + 1) hi
        cases i <;> simp only [JumpRange] at h ⊢
        all_goals first | trivial | (dsimp [Stmt.size]; omega)
      · trivial
      · dsimp [JumpRange, Stmt.size]; omega
      · have h := ha (entry + b.size + 3) hi
        cases i <;> simp only [JumpRange] at h ⊢
        all_goals first | trivial | (dsimp [Stmt.size]; omega)
  | whilePos r b hb =>
      simp only [fragment_whilePos, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with ((rfl | rfl | rfl) | hi) | (rfl | rfl)
      · dsimp [JumpRange, Stmt.size]; omega
      · trivial
      · dsimp [JumpRange, Stmt.size]; omega
      · have h := hb (entry + 3) hi
        cases i <;> simp only [JumpRange] at h ⊢
        all_goals first | trivial | (dsimp [Stmt.size]; omega)
      · trivial
      · dsimp [JumpRange, Stmt.size]; omega

end LinftySVP.Algorithm.ReturningHorizonBounds
