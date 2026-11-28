import LinftySVP.WordRAM.Compiler

/-! # The shared dispatcher's code positions and full-program lookups -/

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose

theorem blocks_length (P is : SourceProgram) (pc : ℕ) :
    (blocks P pc is).length = (is.map size).sum := by
  induction is generalizing pc with
  | nil => rfl
  | cons i is ih =>
    simp only [blocks, List.length_append, (instruction i _ _ _ _).sized,
      instruction_size, List.map_cons, List.sum_cons, ih]

theorem blocks_append (P front tail : SourceProgram) (pc : ℕ) :
    blocks P pc (front ++ tail) = blocks P pc front ++ blocks P (pc + front.length) tail := by
  induction front generalizing pc with
  | nil => simp [blocks]
  | cons i front ih =>
    have he : pc + 1 + front.length = pc + (front.length + 1) := by omega
    simp only [List.cons_append, blocks, ih, List.append_assoc, List.length_cons, he]

theorem label_succ (P : SourceProgram) (pc : ℕ) (i : SourceInstr) (hi : P[pc]? = some i) :
    label P (pc + 1) = label P pc + size i := by
  simp only [label, List.take_add_one, hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem label_length (P : SourceProgram) : label P P.length = (P.map size).sum := by
  simp [label]

theorem label_outOfRange (P : SourceProgram) (pc : ℕ) (hp : P.length ≤ pc) :
    label P pc = label P P.length := by simp [label, List.take_of_length_le hp]

theorem program_length (P : SourceProgram) : (program P).length = label P P.length + 1 := by
  simp only [program, List.length_append, blocks_length, List.length_cons, List.length_nil,
    label_length]

theorem program_halt (P : SourceProgram) : (program P)[label P P.length]? = some .halt := by
  dsimp only [program]
  have hl : (blocks P 0 P).length = label P P.length := by rw [blocks_length, label_length]
  rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]
  rfl

theorem instruction_at (P : SourceProgram) (pc : ℕ) (i : SourceInstr)
    (hi : P[pc]? = some i) :
    CallCodeAt (program P) (label P pc)
      ((instruction i (pc + 1) (min P.length (sourceTarget i))
        (label P (sourceTarget i)) (label P (pc + 1))).code (label P pc) (label P (pc + 1))) := by
  have hpc : pc < P.length := List.getElem?_eq_some_iff.mp hi |>.1
  have hsplit : P = P.take pc ++ i :: P.drop (pc + 1) := by
    have h := List.take_append_drop pc P
    have hdrop : P.drop pc = i :: P.drop (pc + 1) := by
      exact List.drop_eq_getElem_cons hpc |>.trans (by
        simp only [(List.getElem?_eq_some_iff.mp hi).2])
    rw [hdrop] at h
    exact h.symm
  have hbody : blocks P 0 P = blocks P 0 (P.take pc) ++ blocks P pc (i :: P.drop (pc + 1)) := by
    have hh := congrArg (blocks P 0) hsplit
    rw [blocks_append, List.length_take, Nat.min_eq_left hpc.le, Nat.zero_add] at hh
    exact hh
  have hfront : (blocks P 0 (P.take pc)).length = label P pc := by rw [blocks_length]; rfl
  intro j hj
  dsimp only [program]
  rw [hbody, List.append_assoc, List.getElem?_append_right (by rw [hfront]; omega), hfront,
    Nat.add_sub_cancel_left]
  dsimp only [blocks]
  rw [List.append_assoc, List.getElem?_append_left hj]

theorem instruction_end (P : SourceProgram) (pc : ℕ) (i : SourceInstr)
    (hi : P[pc]? = some i) :
    label P pc + (instruction i (pc + 1) (min P.length (sourceTarget i))
      (label P (sourceTarget i)) (label P (pc + 1))).size = label P (pc + 1) := by
  rw [instruction_size, label_succ P pc i hi]

end LinftySVP.WordRAM.Compiler
