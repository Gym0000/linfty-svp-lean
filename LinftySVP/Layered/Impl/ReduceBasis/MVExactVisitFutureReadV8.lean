import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitWordRunV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
open Algorithm Structured Kit ArrayKernel VisitAccess

def checksNow (r : ℕ) : Instr → Bool
  | .add _ a b | .sub _ a b | .mul _ a b | .ediv _ a b | .emod _ a b => r==a || r==b
  | .load _ p | .store p _ => r==p
  | _ => false

private theorem checked {r H W u o} (raw : WordRAM.Compiler.InstructionBounds H W u o)
    (h : checksNow r o=true) : bits (u r)≤W := by
  cases o <;> simp_all [checksNow,WordRAM.Compiler.InstructionBounds] <;> aesop

def passes (r : ℕ) : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ | .load d _ => r != d
  | _ => false

private theorem passStep {r o} (ok : passes r o=true) (pc : ℕ) (u : Memory) :
    (o.exec pc u).1=pc+1 ∧ (o.exec pc u).2 r=u r := by
  cases o <;> simp_all [passes,FasterSVP.RAM.Instr.exec,Finsupp.update_apply]

def soon (P : Program) (r : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,pc => (P[pc]?).any fun o => checksNow r o || passes r o && soon P r n (pc+1)

def Anytime (P : Program) (s : State) (Q : Memory → Instr → Prop) :=
  ∀ j z, z∈(run P j s).support → z.halted=false → ∀ o, P[z.pc]?=some o → Q z.mem o

theorem oneMore {P s j} {z : State} (reached : z∈(run P j s).support) (live : z.halted=false)
    (o : Instr) (fetch : P[z.pc]?=some o) (silent : P.all ShortBank.quiet=true) :
    deterministicState z o∈(run P (j+1) s).support := by
  have q := List.all_eq_true.mp silent o (List.mem_of_getElem? fetch)
  have det : o≠.halt ∧ ∀ r, o≠.randBit r := ⟨by rintro rfl; contradiction,by rintro r rfl; contradiction⟩
  rw [show j+1=j+(1:ℕ) from rfl,run_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,reached,by rw [run_one,step_deterministic P z o live fetch det.1 det.2]; simp⟩

theorem seenSoon {P s H W} (silent : P.all ShortBank.quiet=true)
    (bounds : Anytime P s (WordRAM.Compiler.InstructionBounds H W)) (r n : ℕ) {j z}
    (reach : z∈(run P j s).support) (live : z.halted=false) (ok : soon P r n z.pc=true) : bits (z.mem r)≤W := by
  induction n generalizing j z with
  | zero => contradiction
  | succ n ih =>
    cases fetch : P[z.pc]? with
    | none => simp [soon,fetch] at ok
    | some o =>
      rcases (by simpa only [soon,fetch,Option.any_some,Bool.or_eq_true,Bool.and_eq_true] using ok :
        checksNow r o=true ∨ passes r o=true ∧ soon P r n (z.pc+1)=true) with h|⟨pass,next⟩
      · exact checked (bounds j z reach live o fetch) h
      · have eff := passStep pass z.pc z.mem
        have pc : (deterministicState z o).pc=z.pc+1 := eff.1
        simpa only [show (deterministicState z o).mem r=z.mem r from eff.2] using (ih (oneMore reach live o fetch silent) rfl (pc ▸ next))

theorem jumpWidth {P s H W j z r target} (silent : P.all ShortBank.quiet=true)
    (bounds : Anytime P s (WordRAM.Compiler.InstructionBounds H W)) (reach : z∈(run P j s).support)
    (live : z.halted=false) (fetch : P[z.pc]?=some (.jmpPos r target))
    (ok : soon P r 4 target && soon P r 4 (z.pc+1)) : bits (z.mem r)≤W := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
  let o : Instr := .jmpPos r target
  apply seenSoon silent bounds r 4 (oneMore reach live o fetch silent) rfl
  change soon P r 4 (if 0<z.mem r then target else z.pc+1)=true
  split <;> assumption

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
