import LinftySVP.WordRAM.Trace

/-! # Reusable returning Word-RAM calls and random composition

The same certificate packages fixed target text, a stopping distribution and
actual word time/dense peak. Arbitrary caller continuations are part of the
correctness statement. Deterministic arithmetic traces and genuine fair-bit
instructions use this common interface.
-/

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

structure Body where
  size : ℕ
  code : ℕ → ℕ → Program
  sized : ∀ p q, (code p q).length = size
  oracleFree : ∀ p q, (code p q).OracleFree

namespace Body

def seq (a b : Body) : Body where
  size := a.size + b.size
  code p q := a.code p (p + a.size) ++ b.code (p + a.size) q
  sized p q := by simp [a.sized, b.sized]
  oracleFree p q := by
    intro i hi r
    rcases List.mem_append.mp hi with hi | hi
    · exact a.oracleFree _ _ i hi r
    · exact b.oracleFree _ _ i hi r

def atom (i : Instr) (hi : ∀ a, i ≠ .oracle a) : Body where
  size := 1
  code _ _ := [i]
  sized _ _ := rfl
  oracleFree _ _ := by simpa [Program.OracleFree] using hi

def fairBit (destination : ℕ) : Body where
  size := 2
  code _ q := [.randBit destination, .jnz oneReg q]
  sized _ _ := rfl
  oracleFree _ _ := by simp [Program.OracleFree]

end Body

/-- Calls expose pre/post memory relations. Program positions stay inside the
backend proof; higher-level certificates only instantiate the final wrapper. -/
structure Call (w capacity : ℕ) (body : Body) (pre : Memory → Prop) where
  law : ℕ → ℕ → State → PMF (ℕ × State)
  steps : Memory → ℕ
  within : ∀ p q s, pre s.mem → ∀ z ∈ (law p q s).support, z.1 ≤ steps s.mem
  returns : ∀ p q s, pre s.mem → s.pc = p → s.halted = false →
    ∀ z ∈ (law p q s).support, z.2.pc = q ∧ z.2.halted = false
  resources : ∀ p q s, pre s.mem → ∀ z ∈ (law p q s).support,
    z.2.time = s.time + z.1 ∧ z.2.peak ≤ max s.peak (w * capacity)
  live : ∀ p q s, pre s.mem → usedCells s.mem ≤ capacity →
    ∀ z ∈ (law p q s).support, usedCells z.2.mem ≤ capacity
  correct : ∀ p q C s fuel, pre s.mem → s.pc = p → s.halted = false →
    CallCodeAt C p (body.code p q) → steps s.mem ≤ fuel →
    run w C fuel s = (law p q s).bind (fun z => run w C (fuel - z.1) z.2)

namespace Call

def bitResult (w destination q : ℕ) (s : State) (bit : Bool) : State :=
  let m := s.mem.update destination (if bit then 1 else 0)
  (s.advance w (s.pc + 1) m false).advance w q m false

/-- A real fair-bit leaf with its charged continuation jump. Its law is valid
in an arbitrary random caller and after any supported history. -/
def fairBit (w capacity destination : ℕ) (hd : destination < capacity)
    (hfresh : destination ≠ oneReg) :
    Call w capacity (Body.fairBit destination)
      (fun m => m oneReg = 1 ∧ usedCells m ≤ capacity) where
  law _ q s := coin.map fun b => (2, bitResult w destination q s b)
  steps _ := 2
  within _ _ _ _ z hz := by
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact le_rfl
  returns _ _ _ _ _ _ z hz := by
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ⟨rfl, rfl⟩
  resources p q s hs z hz := by
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hm := usedCells_update_le s.mem destination (if b then 1 else 0) capacity hs.2 hd
    have hb : spaceBits w (s.mem.update destination (if b then 1 else 0)) ≤ w * capacity :=
      Nat.mul_le_mul_left w hm
    constructor
    · simp [bitResult, State.advance, Nat.add_assoc]
    · change max (max s.peak (spaceBits w _)) (spaceBits w _) ≤ _
      exact max_le (max_le (le_max_left _ _) (hb.trans (le_max_right _ _))) (hb.trans (le_max_right _ _))
  live p q s hs hm z hz := by
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact usedCells_update_le s.mem destination (if b then 1 else 0) capacity hm hd
  correct p q C s fuel hs hp hr hc hf := by
    have h0 : C[s.pc]? = some (.randBit destination) := by
      rw [hp]
      simpa only [Body.fairBit, Nat.add_zero, List.getElem?_cons_zero] using hc 0 (by simp [Body.fairBit])
    have h1 : C[s.pc + 1]? = some (.jnz oneReg q) := by
      rw [hp]
      simpa only [Body.fairBit, List.getElem?_cons_succ, List.getElem?_cons_zero] using hc 1 (by simp [Body.fairBit])
    have he : run w C 2 s = coin.map (bitResult w destination q s) := by
      change (step w C s).bind (fun t => (step w C t).bind (fun u => PMF.pure u)) = _
      simp only [PMF.bind_pure]
      simp only [step, stepO, hr, Bool.false_eq_true, ↓reduceIte, h0, PMF.bind_map,
        State.advance, h1]
      congr 1
      funext b
      simp [bitResult, h1, Finsupp.update_apply, Ne.symm hfresh, hs.1, Instr.exec, State.advance]
    rw [show fuel = 2 + (fuel - 2) by omega]
    change runO w noOracle C (2 + (fuel - 2)) s = _
    rw [runO_add]
    change (run w C 2 s).bind (run w C (fuel - 2)) = _
    rw [he]
    simp only [PMF.bind_map, Function.comp_def]
    congr 1
    funext b
    congr 1
    omega

end Call
end LinftySVP.WordRAM
