import LinftySVP.Layered.Impl.ReduceBasis.MVExactVolumeV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenItemV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def layoutParts : List Text := [SlideWorkspace.mulSlot 68 69 72,SlideWorkspace.offset 68 68 1,
  SlideWorkspace.offset 60 11 7,SlideWorkspace.offset 61 60 96,SlideWorkspace.twoWords 71 0 55,
  SlideWorkspace.addSlot 62 61 71,SlideWorkspace.twoWords 70 55 55,SlideWorkspace.addSlot 63 62 70,
  SlideWorkspace.addSlot 64 63 55,SlideWorkspace.addSlot 65 64 70,SlideWorkspace.mulSlot 71 74 68,
  SlideWorkspace.addSlot 66 65 71,SlideWorkspace.twoWords 71 0 55,SlideWorkspace.addSlot 71 71 55,
  SlideWorkspace.mulSlot 71 68 71,SlideWorkspace.addSlot 67 66 71]

def layoutArgs (fp cur m d rounds : ℕ) := [reg 14 fp,field fp 0 m,field fp 55 d,
  field fp 11 cur,field fp 72 3,field fp 74 5,field fp 69 rounds]

def childLayoutFields {m d} (D : Mat m d) (fp child : ℕ) :=
  let a := Mapped.shortArgs D
  [field fp 60 child,field fp 61 (SlidePort.basisBase child),
    field fp 62 (SlidePort.changeBase child m d),field fp 63 (SlidePort.coeffBase child m d),
    field fp 64 (SlidePort.outputBase child m d),field fp 65 (SlidePort.descBase child m d),
    field fp 66 (SlidePort.dataBase child a .shortVia),field fp 67 (SlidePort.scratchBase child a .shortVia)]

def layoutWrites (fp : ℕ) : Finset ℕ := {152,153,155} ∪ Finset.Ico (fp+60) (fp+72)
local macro "layout_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "layout_sub" : tactic => `(tactic|
  (intro i h; simp [layoutWrites] at h ⊢; omega))

theorem child_layout_tail {m d} (D : Mat m d) (f : ℕ) :
    let count := SlideHistory.rounds D (half d)*3+1
    let dir := f+96+2*(m*d)+2*(d*d)+d+2*(d*d)
    let data := dir+5*count
    SlidePort.descBase f m d=dir ∧
      SlidePort.dataBase f (Mapped.shortArgs D) .shortVia=data ∧
      SlidePort.scratchBase f (Mapped.shortArgs D) .shortVia=data+count*(2*(m*d)+d) := by
  dsimp only
  obtain ⟨slots,rank⟩ := ConditionProgram.half_slots D
  have wide : d ≤ 2*(d*d) := by have := Nat.le_mul_self d; omega
  simp only [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,
    SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords,max_eq_left wide,
    slots,rank,Nat.mul_comm 3,true_and]
  ring

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold layoutArgs; layout_reads); (· layout_sub)))
theorem layout_arithmetic {m d} (D : Mat m d) (fp cur : ℕ) (hf : 257<fp) :
    PaidRule (code (seqs layoutParts)) (layoutWrites fp) (layoutArgs fp cur m d (SlideHistory.rounds D (half d)))
      (childLayoutFields D fp (cur+7)) 157 := by
  let R := SlideHistory.rounds D (half d)
  let count := R*3+1
  let f := cur+7
  let b := f+96
  let u := b+2*(m*d)
  let z := u+2*(d*d)
  let out := z+d
  let dir := out+2*(d*d)
  let data := dir+5*count
  obtain ⟨ds,dt,wk⟩ := child_layout_tail D f
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs (layoutParts.map code)) _ _ _
  apply beginRule
  adv (multiply_parent fp 68 69 72 R 3 hf)
  adv (offset_parent fp 68 68 (R*3) 1 hf)
  adv (offset_parent fp 60 11 cur 7 hf)
  adv (offset_parent fp 61 60 f 96 hf)
  adv (two_parent fp 71 0 55 m d hf)
  adv (add_parent fp 62 61 71 b (2*(m*d)) hf)
  adv (two_parent fp 70 55 55 d d hf)
  adv (add_parent fp 63 62 70 u (2*(d*d)) hf)
  adv (add_parent fp 64 63 55 z d hf)
  adv (add_parent fp 65 64 70 out (2*(d*d)) hf)
  adv (multiply_parent fp 71 74 68 5 count hf)
  adv (add_parent fp 66 65 71 dir (5*count) hf)
  adv (two_parent fp 71 0 55 m d hf)
  adv (add_parent fp 71 71 55 (2*(m*d)) d hf)
  adv (multiply_parent fp 71 68 71 count (2*(m*d)+d) hf)
  adv (add_parent fp 67 66 71 data (count*(2*(m*d)+d)) hf)
  apply finishRule
  change Journal.Reads _ (childLayoutFields D fp f)
  simp only [childLayoutFields,wk,dt,ds,SlidePort.basisBase,SlidePort.changeBase,SlidePort.coeffBase,
    SlidePort.outputBase,SlideCalls.frameWords]
  layout_reads

def canonicalInputs {m d} (D : Mat m d) (fp cur source : ℕ) :=
  [reg 14 fp,field fp 0 m,field fp 55 d,field fp 20 source,field fp 5 (half d),field fp 11 cur,
    field fp 72 3,field fp 74 5,SlideMemory.basis source D]

theorem canonical_layout_uniform {m d} (D : Mat m d) (fp cur source : ℕ) (hf : 257<fp)
    (fe : fp+96 ≤ cur) (src : Buffer fp cur source (2*(m*d))) (ad : SlideOracleV2.Admissible D) :
    PaidRule (code ConditionProgram.canonicalLayout) (volumeWrites fp cur m d ∪ layoutWrites fp)
      (canonicalInputs D fp cur source) (childLayoutFields D fp (cur+7)) (SlideGram.frameSteps D (half d)+157) := by
  change PaidRule (.seq (code (SlideMatrices.volume 0 55 20 5 69 71)) (code (seqs layoutParts))) _ _ _ _
  apply startPaid
  apply advancePaid (short_volume_uniform D fp cur source (half d) hf fe src ad)
  · unfold canonicalInputs; slide_read_sources
  · exact Finset.subset_union_left
  apply SlideInstall.keepPaid (layout_arithmetic D fp cur hf) Finset.subset_union_right
  · intro u h; apply Journal.read h
    unfold layoutArgs canonicalInputs; slide_read_sources
    all_goals apply (park_scalar ..).mpr <;>
      simp [volumeWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega
  · intro _ _ _ _ out; exact out

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
