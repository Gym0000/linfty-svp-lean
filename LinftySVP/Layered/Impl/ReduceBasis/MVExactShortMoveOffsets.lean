import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerHints

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.MoveTail
open Algorithm Structured Kit ArrayKernel PointerChart VisitAccess

def text := seqs SlideMove.finishTexts
def program := fragment ctl (lowered text) 0
def hints (pc : ℕ) : List (ℕ × Floor) := if pc=146 then [(146,.nonneg),(147,.nonneg)] else []
private def slice : Program := [
  .sub 146 180 167, .sub 147 178 167, .sub 144 167 180, .jmpPos 144 166,
  .sub 144 167 178, .jmpPos 144 153, .sub 144 168 146, .jmpPos 144 131,
  .sub 144 180 178, .jmpPos 144 128, .sub 144 178 180, .jmpPos 144 125,
  .const 142 1, .const 256 1, .jmpPos 256 126, .const 142 0,
  .const 256 1, .jmpPos 256 129, .const 142 0, .const 256 1,
  .jmpPos 256 151, .sub 144 168 147, .jmpPos 144 146, .sub 144 180 178,
  .jmpPos 144 143, .sub 144 178 180, .jmpPos 144 140, .const 142 1,
  .const 256 1, .jmpPos 256 141, .const 142 0, .const 256 1,
  .jmpPos 256 144, .const 142 0, .const 256 1, .jmpPos 256 151,
  .mul 140 147 168]
private theorem matching : verifyRows (sliceRow 110 slice) 0 program=true := by decide +kernel
theorem quiet : program.all ShortBank.quiet=true := by decide +kernel

private def signs (pc : ℕ) (u : Memory) := if pc=111 then u 146=u 180-u 167 else
  if pc=112 then u 146=u 180-u 167 ∧ u 147=u 178-u 167 else
  if pc=113 then u 144= -u 146 ∧ u 147=u 178-u 167 else
  if pc=114 then 0≤u 146 ∧ u 147=u 178-u 167 else
  if pc=115 then 0≤u 146 ∧ u 144= -u 147 else
  if 116≤pc ∧ pc≤146 then 0≤u 146 ∧ 0≤u 147 else True

private theorem transition {pc u o} (fetch : program[pc]?=some o) (h : signs pc u) :
    signs (o.exec pc u).1 (o.exec pc u).2 := by
  apply sliceStep matching (J := fun _ _ => True) (I := signs) _ _ fetch trivial h
  · intro pc u free
    change pc≤110 ∨ 147≤pc at free
    simp only [signs]; split_ifs <;> first | trivial | omega
  · intro j hj u o get _ pre
    change j<37 at hj
    interval_cases j <;> simp [slice] at get <;> subst o
    all_goals simp only [FasterSVP.RAM.Instr.exec]
    all_goals try (change signs (if _ then _ else _) _; split)
    all_goals norm_num [signs,Finsupp.update_apply] at pre ⊢ <;> first | trivial | omega

theorem facts {fp : ℕ} {u : Memory} {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) :
    Hints.Valid hints fp z.pc z.mem := by
  have h := VisitAccess.invariant (I := signs) quiet (s := (⟨0,u,false,0,0⟩ : State)) (by trivial)
    (fun _ _ _ _ state _ fetch => transition fetch state) k z reach
  intro r floor member
  by_cases site : z.pc=146
  · simp only [hints,site,ite_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals simp [site,signs,Floor.Valid] at h ⊢ <;> omega
  · simp [hints,site] at member

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.MoveTail
