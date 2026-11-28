import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallRangesV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitSliceV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel VisitAccess

private def embedSlice : Program :=
  [ .sub 146 180 167, .sub 147 178 167, .sub 144 167 180, .jmpPos 144 5576,
    .sub 144 167 178, .jmpPos 144 5563, .sub 144 168 146, .jmpPos 144 5541,
    .sub 144 180 178, .jmpPos 144 5538, .sub 144 178 180, .jmpPos 144 5535,
    .const 142 1, .const 256 1, .jmpPos 256 5536, .const 142 0,
    .const 256 1, .jmpPos 256 5539, .const 142 0, .const 256 1,
    .jmpPos 256 5561, .sub 144 168 147, .jmpPos 144 5556, .sub 144 180 178,
    .jmpPos 144 5553, .sub 144 178 180, .jmpPos 144 5550, .const 142 1,
    .const 256 1, .jmpPos 256 5551, .const 142 0, .const 256 1,
    .jmpPos 256 5554, .const 142 0, .const 256 1, .jmpPos 256 5561,
    .mul 140 147 168, .add 140 140 146, .add 140 140 140, .add 140 164 140,
    .load 142 140 ]

private theorem embedCode : verifyRows (sliceRow 5520 embedSlice) 0 program=true := by decide +kernel

attribute [local irreducible] chart program

private def offsets (pc : ℕ) (u : Memory) : Prop :=
  if pc=5521 then u 146=u 180-u 167 else
  if pc=5522 then u 146=u 180-u 167 ∧ u 147=u 178-u 167 else
  if pc=5523 then u 144= -u 146 ∧ u 147=u 178-u 167 else
  if pc=5524 then 0≤u 146 ∧ u 147=u 178-u 167 else
  if pc=5525 then 0≤u 146 ∧ u 144= -u 147 else
  if 5526≤pc ∧ pc≤5556 then 0≤u 146 ∧ 0≤u 147 else
  if pc=5557 then 0≤u 140 ∧ 0≤u 146 else
  if pc=5558 ∨ pc=5559 then 0≤u 140 else
  if pc=5560 then 258≤u 140 else True

private def embedCtx (pc : ℕ) (u : Memory) :=
  (pc=5556 → 0≤u 168) ∧ (pc=5559 → 258≤u 164)

private theorem offsetStep {pc u o} (fetch : program[pc]?=some o) (input : embedCtx pc u) (f : offsets pc u) :
    offsets (o.exec pc u).1 (o.exec pc u).2 := by
  apply sliceStep embedCode (J := embedCtx) (I := offsets) _ _ fetch input f
  · intro pc u free
    change pc≤5520 ∨ 5561≤pc at free
    simp only [offsets]; split_ifs <;> first | trivial | omega
  · intro j hj u o get ctx state
    change j<41 at hj
    interval_cases j <;> simp [embedSlice] at get <;> subst o
    all_goals clear fetch input f
    all_goals norm_num [embedCtx,offsets] at ctx state
    all_goals try obtain ⟨aa,bb⟩ := state
    all_goals simp only [FasterSVP.RAM.Instr.exec]
    all_goals try (change offsets (if _ then _ else _) _; split)
    all_goals norm_num [offsets,Finsupp.update_apply] <;>
      (repeat' apply And.intro) <;> first | trivial | omega | positivity | nlinarith

theorem embedAddress {fp} (hp : 257<fp) {u : Memory} (entry : (chart 0).TrueAt fp u)
    {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) (site : z.pc=5560) :
    258≤z.mem 140 := by
  have h := invariant (P := program) (I := offsets) quiet (s := (⟨0,u,false,0,0⟩ : State)) (by trivial)
    (fun j a ha _ sign o fetch => offsetStep fetch (by
      have facts := (atState hp entry ha).1
      constructor
      · intro pc
        rw [pc] at facts
        exact (regValid facts 168).1 .nonneg (by decide +kernel)
      · intro pc
        rw [pc] at facts
        exact (regValid facts 164).1 .address (by decide +kernel)) sign) k z reach
  simpa [offsets,site] using h

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
