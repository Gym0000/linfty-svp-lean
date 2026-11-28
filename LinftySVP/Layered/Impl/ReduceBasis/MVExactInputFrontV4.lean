import LinftySVP.Layered.Impl.ReduceBasis.MVExactProductV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublishV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

def widthWrites (fp i : ℕ) := insert (fp+i) numericalBank

local macro "width_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [widthWrites,numericalBank,RegisterBounds.holes,Face.bankArea,
    basicWrites,literalWrites,show ctl=256 from rfl] at * <;> omega))
local macro "width_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; width_bounds)
    | (apply park_plane; intro _ lo hi; width_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· width_reads); (· intro i h; width_bounds)))
theorem width_parent {m d} (B : Mat m d) (fp ms ds bs out p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (code (SlideWorkspace.basisWidth ms ds bs out)) (widthWrites fp out)
      [reg 14 fp,field fp ms m,field fp ds d,field fp bs p,SlideMemory.basis p B]
      [field fp out (width B)] (3+(9+(1+(matrixFee m d (width B)+(3+0))))) := by
  change PaidRule (seqs [MV.constants,code (SlideWorkspace.basic ms ds bs),op (.add 162 161 161),
    code MV.basisWidth,writeParent out 152]) _ _ _ _
  apply startPaid
  apply advancePaid (SlideStraightCost.paid setRegs (show _=some 3 from rfl))
  · slide_read_sources
  · intro i h; width_bounds
  adv (basic_parent fp ms ds bs m d p hf)
  adv (SlideStraightCost.paid (addReg 162 161 161 d d) (show _=some 1 from rfl))
  rw [show d+d=2*d by omega]
  apply advancePaid (meter_bank B p hp)
  · unfold matrixArgs literals; width_reads
  · exact Finset.subset_insert ..
  adv (SlideStraightCost.paid (write_parent fp out (width B) 152 (by decide)) (show _=some 3 from rfl))
  exact finishPaid (by width_reads)

def frontInputs {m d} (B : Mat m d) (s : Run (Change d)) (parent origin up dir c : ℕ) :=
  reg 14 parent :: (publishFields s parent m origin up dir c ++ [SlideMemory.basis origin B,SlideMemory.change up s.out])

def frontStored {m d} (B : Mat m d) (s : Run (Change d)) (parent c up dir : ℕ) :=
  [reg 14 parent,field parent 79 (width B),field parent 10 up,field parent 76 dir,
    field parent 58 s.calls.length,field parent 0 m,field parent 1 d,field parent 18 c,
    field parent 11 (c+2*(m*d)),field parent 12 s.localOps,field parent 13 s.peak,
    SlideMemory.basis c (C5.applyChange B s.out),SlideMemory.change up s.out]

def frontWrites (parent c m d : ℕ) := numericalBank ∪ {parent+11,parent+18,parent+42,parent+43,
  parent+48,parent+50,parent+79} ∪ Finset.Ico c (LLL.limit (c+2*(m*d)) m d)

def inputFee {m d} (B : Mat m d) (U : Change d) :=
  27+(applyFee m d (width B+width (intMatrixRat U))+
    ((3+(9+(1+(matrixFee m d (width B)+(3+0)))))+0))

local macro "front_bounds" : tactic => `(tactic|
  (simp only [frontWrites,productWrites,widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))

theorem input_front_uniform {m d} (B : Mat m d) (s : Run (Change d)) (parent origin dir c : ℕ)
    (ho : 257<origin) (endB : origin+2*(m*d)=parent) (sep : parent+96+2*(d*d) ≤ c) :
    let up := parent+96
    PaidRule (code exactInputFront) (frontWrites parent c m d)
      (frontInputs B s parent origin up dir c) (frontStored B s parent c up dir) (inputFee B s.out) := by
  intro up
  let fp := c+2*(m*d)
  let room : MatrixRoom m d := {
    fp := parent, b := origin, u := up, out := c, p := fp, high := (by omega),
    frameEnd := by change parent+96 ≤ c+2*(m*d); omega,
    basisFrame := ⟨ho,Or.inl endB.le⟩, changeFrame := ⟨by dsimp [up]; omega,Or.inr le_rfl⟩,
    outFrame := ⟨by omega,Or.inr (by change parent+96 ≤ c; omega)⟩,
    basisEnd := by dsimp [fp]; omega, changeEnd := by dsimp [fp,up]; omega, outEnd := le_rfl }
  have applied := apply_parent room 1 2 10 18 B s.out (Or.inl (by decide)) (by decide) (by decide) (by decide)
  dsimp only [room,productWrites,applyArgs] at applied
  have big := numericalRoom fp m d
  have cap : fp ≤ LLL.limit fp m d := by omega
  change PaidRule (seqs [code (SlideCalls.matrix 18 0 1),code (SlideMatrices.applyChange 0 1 2 10 18),
    code (SlideWorkspace.basisWidth 0 1 2 79)]) _ _ _ _
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (matrix_parent parent 18 0 1 m d c (by omega) (by decide)
    (by decide) (by decide) (by decide)) (show _=some 27 from rfl))
  · unfold frontInputs publishFields; slide_read_sources
  · intro i h; front_bounds
  apply advancePaid applied
  · unfold frontInputs publishFields; slide_read_sources
    all_goals first | (apply (park_scalar ..).mpr; simp <;> omega)
                    | (apply park_plane; intro i l r; simp <;> omega)
  · intro i h; dsimp only [fp] at h cap; front_bounds
  apply advancePaid (width_parent B parent 0 1 2 79 origin (by omega) ho)
  · unfold frontInputs publishFields; slide_read_sources
    all_goals first | (apply (park_scalar ..).mpr; simp [numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
                    | (apply park_plane; intro i l r; simp [numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
  · intro i h; front_bounds
  apply finishPaid
  unfold frontStored frontInputs publishFields
  slide_read_sources
  all_goals first | (apply (park_scalar ..).mpr; simp [widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
                  | (apply park_plane; intro i l r; simp [widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
