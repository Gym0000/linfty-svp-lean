import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFetchV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
open Algorithm Structured Kit ArrayKernel

def allowsTarget (s : ℕ → Bool) (pc : ℕ) : Instr → Bool
  | .jmpPos _ dst => s dst && s (pc+1)
  | .halt => s pc
  | _ => s (pc+1)

theorem actualTarget {s pc o} (h : allowsTarget s pc o=true) (u : Memory) : s (o.exec pc u).1=true := by
  cases o <;> try exact h
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp h
  simp only [FasterSVP.RAM.Instr.exec]; split <;> assumption

/-- A finite code slice checked at its physical PCs, including all external
edges that can enter its interior. The exit may branch to any valid successor. -/
def sliceRow (lo : ℕ) (xs : Program) (pc : ℕ) (o : Instr) :=
  if lo≤pc ∧ pc<lo+xs.length then decide (xs[pc-lo]?=some o)
  else allowsTarget (fun q => decide (q≤lo ∨ lo+xs.length≤q)) pc o

theorem sliceStep {P lo xs} (matchCode : verifyRows (sliceRow lo xs) 0 P=true)
    {I J : ℕ → Memory → Prop} (free : ∀ pc u, pc≤lo ∨ lo+xs.length≤pc → I pc u)
    (localStep : ∀ j, j<xs.length → ∀ u o, xs[j]?=some o → J (lo+j) u → I (lo+j) u →
      I (o.exec (lo+j) u).1 (o.exec (lo+j) u).2)
    {pc u o} (fetch : P[pc]?=some o) (ctx : J pc u) (entry : I pc u) :
    I (o.exec pc u).1 (o.exec pc u).2 := by
  have ok : sliceRow lo xs pc o=true := by simpa using atFetch P matchCode fetch
  by_cases inside : lo≤pc ∧ pc<lo+xs.length
  · have get := of_decide_eq_true (by simpa [sliceRow,inside] using ok : decide (xs[pc-lo]?=some o)=true)
    have eq : lo+(pc-lo)=pc := by omega
    simpa only [eq] using (localStep (pc-lo) (by omega) u o get (by simpa only [eq] using ctx) (by simpa only [eq] using entry))
  · apply free
    exact of_decide_eq_true (actualTarget (by simpa only [sliceRow,inside,ite_false] using ok) u)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
