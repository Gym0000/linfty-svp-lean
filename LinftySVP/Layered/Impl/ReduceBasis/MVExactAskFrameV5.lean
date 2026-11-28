import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallOracleV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private save_six ask_enter from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallAskV4

/-- Exact frame slots used by the two copies and the six parked controls.
The active rank at 55 and the directory at 76 stay available to the caller. -/
def askPreparedWrites (fp cur m d : ℕ) := Face.bankArea ∪ {fp+48,fp+51,fp+52} ∪
  Finset.Ico (fp+88) (fp+94) ∪ Finset.Ico (cur+5+d) (askWork cur m d+2*(m*d))

local macro "tight_bounds" : tactic => `(tactic|
  (simp only [saveWrites,askEnterWrites,askPreparedWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,
    SlideCopy.ctr,Port.reg,Face.bankArea,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
    show ctl=256 from rfl] at * <;> omega))
local macro "tight_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; tight_bounds)
    | (apply park_plane; intro i lo hi; tight_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold directAskArgs initialControls; tight_reads); (· intro i h; tight_bounds)))
theorem tight_ask_setup {m d} (D : Mat m d) (fp cur src : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ cur)
    (fromD : Buffer fp cur src (2*(m*d))) :
    PaidRule (code (seqs (SlideAsk.prepareTexts 0 55 20))) (askPreparedWrites fp cur m d)
      (directAskArgs D fp cur src) (directAskReady D fp cur) (askSetupCost m d) := by
  let dst := cur+5
  let basisPtr := dst+d
  let w := askWork cur m d
  have sh := fromD.high
  have se := fromD.ending
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := fromD.separated
  have endB : basisPtr+2*(m*d)=w := by dsimp [w,basisPtr,dst,askWork]; omega
  change PaidRule (seqs [code (SlideWorkspace.move 52 15),code (SlideWorkspace.addSlot 51 15 55),
    code (SlideMatrices.copyMat 0 55 20 51),code (SlideMatrices.copyMat 0 55 20 11),
    code (seqs (saves 88)),readParent 14 140,readParent 52 15,readParent 11 16,
    readParent 0 17,readParent 55 18,code (block SlideAsk.enterOps)]) _ _ _ _
  apply startPaid
  adv (SlideStraightCost.paid (move_parent fp 52 15 dst hf) (show _=some 6 from rfl))
  adv (SlideStraightCost.paid (add_parent fp 51 15 55 dst d hf) (show _=some 10 from rfl))
  apply advancePaid (copy_plane_uniform D fp 0 55 20 51 src basisPtr hf sh (by omega) (by omega)
    (by decide) (by decide) (Or.inr (by omega)))
  · unfold directAskArgs initialControls; tight_reads
  · intro i h; change basisPtr+2*(m*d)=askWork cur m d at endB; tight_bounds
  apply advancePaid (copy_plane_uniform D fp 0 55 20 11 src w hf sh (by omega) (by omega)
    (by decide) (by decide) (Or.inr (by omega)))
  · unfold directAskArgs initialControls; tight_reads
  · intro i h; change basisPtr+2*(m*d)=askWork cur m d at endB; dsimp only [w] at h; tight_bounds
  adv (save_six fp hf)
  adv (SlideStraightCost.paid (read_parent fp 14 cur 140 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp 52 dst 15 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp 11 w 16 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp 0 m 17 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp 55 d 18 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (ask_enter fp cur dst w m d) (show _=some 12 from rfl))
  exact finishPaid (by unfold directAskReady physicalCallWords askSaved SlideAsk.rankRegs; tight_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
