import LinftySVP.Layered.Impl.ReduceBasis.MVExactCheckedFrameV4
import Mathlib.Tactic.Eval

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
open Algorithm Structured Kit ArrayKernel

deriving instance Lean.ToExpr for Facts

/-- Candidate register bounds for the instructions of a numerical kernel.
Only the instruction checker and its soundness theorem certify the result. -/
def inferTable (P : Program) (initial : Facts) : Table := Id.run do
  let prog := P.toArray
  let mut known : Array (Option Facts) := Array.replicate (prog.size+1) none
  let mut todo := [(0,initial)]
  for _ in [0:2*(prog.size+1)*1030+1] do
    let (pc,incoming)::rest := todo | break
    todo := rest
    if h : pc < known.size then
      let old := known[pc]
      let here := (old.map (Facts.meet incoming)).getD incoming
      if old != some here then
        known := known.set pc (some here)
        if let some o := prog[pc]? then
          match o with
          | .jmpPos r dst =>
            todo := (dst,here.onPositive r)::todo
            if !here.read r .positive then todo := (pc+1,here)::todo
          | .halt => pure ()
          | .store _ _ => todo := (pc+1,here)::todo
          | _ => if let some (d,v) := target here o then
                    todo := (pc+1,here.set d v)::todo
  return known.map fun v => v.getD {}

def holesMask := (2^14 ||| 2^15 ||| 2^16 ||| 2^17 ||| 2^18 ||| 2^19 ||| 2^24 : ℕ)
def holes : Finset ℕ := {14,15,16,17,18,19,24}
theorem hole_bit {i} (h : i∈holes) : i≤256 ∧ holesMask.testBit i=true := by
  simp only [holes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Only the dimensions and basis pointer are constrained for the raw LLL call. -/
def matrixEntry : Facts := ⟨2^160 ||| 2^161 ||| 2^164,2^164,2^164,0⟩

theorem matrix_holds {u : Memory} {m d p : ℕ} (hp : 257<p) (rows : u 160=(m : ℤ))
    (rank : u 161=(d : ℤ)) (base : u 164=(p : ℤ)) : matrixEntry.Holds u := by
  intro i _ k hit
  cases k <;> simp only [Facts.get,Facts.mask,matrixEntry,Nat.testBit_or,Nat.testBit_two_pow,
    Nat.zero_testBit,Bool.or_eq_true,decide_eq_true_eq] at hit
  · rcases hit with (rfl|rfl)|rfl <;> simp [Bound.holds,rows,rank,base]
  · subst i; simp [Bound.holds,base]; omega
  · subst i; simp [Bound.holds,base]; omega
  · contradiction

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
