import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerHints

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualTail
open Algorithm Structured Kit ArrayKernel PointerChart VisitAccess

def text := seqs SlideDualMove.lastTexts
def program := fragment ctl (lowered text) 0
def hints (pc : ℕ) : List (ℕ × Floor) := if pc=1094 then [(130,.positive)] else []
private def slice : Program := [
  .sub 181 160 180, .jmpPos 181 1093, .const 256 1, .jmpPos 256 1118,
  .sub 130 160 180, .const 131 1, .sub 182 130 131, .mul 130 182 170,
  .add 131 163 163, .add 130 130 131, .add 130 167 130, .const 131 1,
  .add 131 130 131, .load 10 130, .load 11 131, .const 11 1,
  .mul 130 180 162, .add 131 184 184, .add 130 130 131, .add 130 173 130,
  .const 131 1, .add 131 130 131, .store 130 10, .store 131 11,
  .const 130 1, .add 180 180 130, .sub 181 160 180, .const 256 1,
  .jmpPos 256 1090]
private theorem matching : verifyRows (sliceRow 1089 slice) 0 program=true := by decide +kernel
theorem quiet : program.all ShortBank.quiet=true := by decide +kernel

private def signs (pc : ℕ) (u : Memory) := if pc=1090 ∨ pc=1116 ∨ pc=1117 then u 181=u 160-u 180 else
  if pc=1092 then u 256=1 else if pc=1093 then 0<u 160-u 180 else
  if pc=1094 then 1≤u 130 else True

private theorem transition {pc u o} (fetch : program[pc]?=some o) (h : signs pc u) :
    signs (o.exec pc u).1 (o.exec pc u).2 := by
  apply sliceStep matching (J := fun _ _ => True) (I := signs) _ _ fetch trivial h
  · intro pc u free
    change pc≤1089 ∨ 1118≤pc at free
    simp only [signs]; split_ifs <;> first | trivial | omega
  · intro j hj u o get _ pre
    change j<29 at hj
    interval_cases j <;> simp [slice] at get <;> subst o
    all_goals simp only [FasterSVP.RAM.Instr.exec]
    all_goals try (change signs (if _ then _ else _) _; split)
    all_goals norm_num [signs,Finsupp.update_apply] at pre ⊢ <;> first | trivial | omega

theorem facts {fp : ℕ} {u : Memory} {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) :
    Hints.Valid hints fp z.pc z.mem := by
  have h := VisitAccess.invariant (I := signs) quiet (s := (⟨0,u,false,0,0⟩ : State)) (by trivial)
    (fun _ _ _ _ state _ fetch => transition fetch state) k z reach
  intro r floor member
  by_cases site : z.pc=1094
  · simp only [hints,site,ite_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    obtain ⟨rfl,rfl⟩ := member
    all_goals simp [site,signs,Floor.Valid] at h ⊢ <;> omega
  · simp [hints,site] at member

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.DualTail
