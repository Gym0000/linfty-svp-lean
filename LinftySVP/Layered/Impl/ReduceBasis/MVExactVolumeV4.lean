import LinftySVP.Layered.Impl.ReduceBasis.MVExactOperandBanksV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFrameV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open RegisterBounds
open ConditionBank (code)

private def volumeProof : BankProof SlideVolume.arrayCode where
  tree := eval% lookupFor (numericInstructions SlideVolume.arrayCode) matrixEntry
  size := eval% (numericInstructions SlideVolume.arrayCode).length+1
  tested := by decide +kernel
  entry := by rfl

def volumeWrites (fp p m d : ℕ) :=
  numericalBank ∪ {fp+48,fp+69,fp+71} ∪ Finset.Ico p (Gram.limit p m d)

local macro "vol_bounds" : tactic => `(tactic|
  (simp only [volumeWrites,numericalBank,RegisterBounds.holes,Face.bankArea,Gram.owned,
    basicWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,show ctl=256 from rfl,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Icc,Finset.mem_Ico] at * <;> omega))
local macro "vol_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; vol_bounds)
    | (apply park_plane; intro i lo hi; vol_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· vol_reads); (· intro i h; vol_bounds)))
/-- Volume at the actual conditioner slots, including both the rounds and
bit counter. Parent controls survive the complete Gram and volume kernel. -/
theorem short_volume_uniform {m d} (B : Mat m d) (fp p bp k : ℕ) (hf : 257<fp)
    (fe : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d))) (ad : SlideOracleV2.Admissible B) :
    let bits := (prefixVolume (denominator B) B (d-k)).num.natAbs.size
    PaidRule (code (SlideMatrices.volume 0 55 20 5 69 71)) (volumeWrites fp p m d)
      [reg 14 fp,field fp 0 m,field fp 55 d,field fp 20 bp,field fp 5 k,field fp 11 p,SlideMemory.basis bp B]
      [field fp 69 (SlideHistory.rounds B k),field fp 71 bits] (SlideGram.frameSteps B k) := by
  intro bits
  have bf : bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp := src.separated
  obtain ⟨ns,nt⟩ := SlideGram.extent p m d
  have raw := volumeProof.sharpen (SlideGram.volumePaid B p k (by omega) ad) (fun _ h =>
    matrix_holds (by omega) ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1))
  change PaidRule (seqs [code (SlideMatrices.copyMat 0 55 20 11),code (SlideWorkspace.basic 0 55 11),
    readParent 5 230,SlideVolume.arrayCode,writeParent 69 190,writeParent 71 206]) _ _ _ _
  apply startPaid
  adv (copy_plane_uniform B fp 0 55 20 11 bp p hf (src.high) (by omega) (by omega) (by decide) (by decide) (Or.inr (src.ending)))
  adv (basic_parent fp 0 55 11 m d p hf)
  adv (SlideStraightCost.paid (read_parent fp 5 k 230 hf) (show _=some 3 from rfl))
  adv raw
  adv (SlideStraightCost.paid (write_parent fp 69 (bits+1) 190 (by decide)) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (write_parent fp 71 bits 206 (by decide)) (show _=some 3 from rfl))
  exact finishPaid (by vol_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
