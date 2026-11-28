import LinftySVP.WordRAM.Compiler
import LinftySVP.WordRAM.CompilerMemory

/-! # The dispatcher's charged private-register reset

Clearing is part of the emitted fixed instruction text. Its trace preserves
all virtual descriptors and old magnitude digits; it never clears source data
or reads the semantic time/peak fields.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

def resetBody (registers : List ℕ) : Body := registers.foldr
  (fun register rest => (setNative register 0).seq rest)
  (asBody (raw [] (by simp [Program.Deterministic])) (by apply plain_raw; simp [Program.OracleFree]))

def resetMemory : List ℕ → Machine.Memory → Machine.Memory
  | [], m => m
  | r :: rs, m => resetMemory rs (m.update (ar r) 0)

def resetWrites (registers : List ℕ) : Finset ℕ := registers.toFinset.image ar

theorem resetMemory_apply (registers : List ℕ) (m : Machine.Memory) (r : ℕ) :
    resetMemory registers m (ar r) = if r ∈ registers then 0 else m (ar r) := by
  induction registers generalizing m with
  | nil => simp [resetMemory]
  | cons a rs ih =>
    rw [resetMemory, ih]
    by_cases hr : r ∈ rs
    · simp [hr]
    · simp only [hr, ↓reduceIte, Finsupp.update_apply, ar_eq_ar, List.mem_cons]
      by_cases he : r = a
      · simp [he]
      · simp [he, hr]

theorem resetMemory_frame (registers : List ℕ) (m : Machine.Memory) :
    Outside (resetWrites registers) m (resetMemory registers m) := by
  intro address ha
  induction registers generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hnot : address ≠ ar r := by
      intro he
      apply ha
      simp [resetWrites, he]
    have htail : address ∉ resetWrites rs := by
      intro he
      apply ha
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨a, by simp only [List.toFinset_cons, Finset.mem_insert]; right; exact ha, he⟩
    rw [resetMemory, ih _ htail]
    simp [Finsupp.update_apply, hnot]

theorem resetMemory_one (registers : List ℕ) (m : Machine.Memory) :
    resetMemory registers m oneReg = m oneReg := by
  apply resetMemory_frame
  rintro h
  obtain ⟨r, _, he⟩ := Finset.mem_image.mp h
  exact one_ne_ar r he.symm

theorem reset_trace (registers : List ℕ) (w capacity p q : ℕ) (C : Program)
    (hc : CallCodeAt C p ((resetBody registers).code p q)) (m : Machine.Memory)
    (ho : m oneReg = 1) (hm : usedCells m ≤ capacity)
    (hcap : ∀ r ∈ registers, ar r < capacity) :
    Trace w C capacity (resetWrites registers) p m (2 * registers.length + 1) q
      (resetMemory registers m) := by
  induction registers generalizing p m with
  | nil =>
    have h0 : C[p]? = some (.jnz oneReg q) := by
      simpa [resetBody, Body.ofBlock, asBody, raw] using hc 0 (by simp [resetBody, asBody, Body.ofBlock, raw])
    exact .cons _ h0 (by simp [Ordinary]) (by simp [Instr.exec, ho]) hm (outside_refl _ _) (.nil _ _)
  | cons r rs ih =>
    change CallCodeAt C p ((set r 0).code p (p + 2) ++ (resetBody rs).code (p + 2) q) at hc
    have hcode : CallCodeAt C p ((set r 0).code p (p + 2)) := by
      intro j hj
      have hh := hc j (by
        simp only [List.length_append, (resetBody rs).sized]
        change j < 2 + (resetBody rs).size
        change j < 2 at hj
        omega)
      simpa only [List.getElem?_append_left hj] using hh
    have htail : CallCodeAt C (p + 2) ((resetBody rs).code (p + 2) q) := by
      intro j hj
      have hh := hc (2 + j) (by
        simp only [List.length_append, (resetBody rs).sized]
        change 2 + j < 2 + (resetBody rs).size
        rw [(resetBody rs).sized (p + 2) q] at hj
        omega)
      change C[p + (2 + j)]? = ((set r 0).code p (p + 2) ++ (resetBody rs).code (p + 2) q)[2 + j]? at hh
      rw [List.getElem?_append_right (by change 2 ≤ 2 + j; omega), show ((set r 0).code p (p + 2)).length = 2 from rfl,
        Nat.add_sub_cancel_left] at hh
      simpa only [Nat.add_assoc] using hh
    have hW : ar r ∈ resetWrites (r :: rs) := by simp [resetWrites]
    have hs := set_trace w p (p + 2) capacity r 0 C hcode (resetWrites (r :: rs)) m hW
      (hcap r (by simp)) hm ho (by positivity)
    have hrest := ih (p + 2) htail (m.update (ar r) 0)
      (by simp [Finsupp.update_apply, one_ne_ar, ho]) (hs.bound hm)
      (fun a ha => hcap a (by simp [ha]))
    have hsub : resetWrites rs ⊆ resetWrites (r :: rs) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨b, by simpa using (List.mem_cons_of_mem r hb), rfl⟩
    convert hs.trans (hrest.weaken hsub) using 1
    · simp only [List.length_cons]
      omega
    · rfl

set_option maxRecDepth 4000 in
theorem clearPrivate_trace (w capacity p q : ℕ) (C : Program)
    (hc : CallCodeAt C p (clearPrivate.code p q)) (m : Machine.Memory)
    (ho : m oneReg = 1) (hm : usedCells m ≤ capacity) (hcap : ar 751 < capacity) :
    Trace w C capacity (resetWrites privateRegisters) p m 1091 q (resetMemory privateRegisters m) := by
  apply reset_trace privateRegisters w capacity p q C hc m ho hm
  intro r hr
  have hle : r ≤ 751 := by
    simp only [privateRegisters, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  dsimp [ar, laneAddr] at hcap ⊢
  omega

theorem clearPrivate_frame (frontier : ℕ) (m : Machine.Memory) :
    Memory.Frame frontier m (resetMemory privateRegisters m) := by
  apply Memory.Frame.of_outside (resetMemory_frame _ _)
  · intro i
    rintro h
    obtain ⟨r, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane r 0 i (by decide) he
  · intro i hi
    rintro h
    obtain ⟨r, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane r 1 i (by decide) he

end LinftySVP.WordRAM.Compiler
