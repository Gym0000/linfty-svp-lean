import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueProduct
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

local macro "width_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [widthWrites,numericalBank,RegisterBounds.holes,Face.bankArea,
    basicWrites,literalWrites,show ctl=256 from rfl] at * <;> omega))
local macro "width_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; width_bounds)
    | (apply park_plane; intro _ lo hi; width_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· width_reads); (· intro i h; width_bounds)))
theorem glueWidthParent (w : Window) {m d} (B : Mat m d) (fp ms ds bs out p : ℕ)
    (hf : 257<fp) (hp : 257<p) (slots : fp+96≤w.hi) (ma : ms<96) (da : ds<96)
    (ba : bs<96) (oa : out<96) (mh : m<w.hi) (dh : d<w.hi) (ph : p<w.hi)
    (last : p+2*(m*d)≤w.hi) (value : (width B).size ≤ (w.env 0).width)
    (words : ∀ i j, Rational.Width (B i j) (w.env 0).width) :
    Top.PRule w (code (SlideWorkspace.basisWidth ms ds bs out)) (widthWrites fp out)
      [reg 14 fp,field fp ms m,field fp ds d,field fp bs p,SlideMemory.basis p B]
      [field fp out (width B)] (3+(9+(1+(matrixFee m d (width B)+(3+0))))) := by
  change Top.PRule w (seqs [MV.constants,code (SlideWorkspace.basic ms ds bs),op (.add 162 161 161),
    code MV.basisWidth,writeParent out 152]) _ _ _ _
  apply Top.beginP
  apply Top.advanceP (InstallWindow.constantsP w (by omega))
  · slide_read_sources
  · intro i h; width_bounds
  adv (glueBasic w fp ms ds bs m d p hf slots ma da ba mh dh ph)
  adv (InstallWindow.addWordsP w 162 161 161 d d (by omega) (Top.bitsBelow dh) (Top.bitsBelow dh))
  rw [show d+d=2*d by omega]
  have met := Top.fillMatrixMeterP w B p hp last mh dh value (fun i j => ⟨(words i j).num,(words i j).den⟩)
  have paid := ShortPage.recoverPaid (meter_bank B p hp) (fun u h => by
    obtain ⟨z,k,st,_,_,_⟩ := met u h
    exact ⟨z,k,st⟩)
  apply Top.advanceP paid
  · unfold matrixArgs literals; width_reads
  · exact Finset.subset_insert ..
  adv (write_parent_in w fp out (width B) 152 (by decide) hf (by omega) (Kern.bits_nat value))
  exact Top.finishP (by width_reads)

local macro "front_bounds" : tactic => `(tactic|
  (simp only [frontWrites,productWrites,widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))

theorem glueInputFront (w : Window) {m d W} (B : Mat m d) (s : Run (Change d)) (parent origin dir c : ℕ)
    (ho : 257<origin) (endB : origin+2*(m*d)=parent) (sep : parent+96+2*(d*d) ≤ c)
    (mh : m<w.hi) (dh : d<w.hi) (pos : 0<d) (limit : LLL.limit (c+2*(m*d)) m d < w.hi)
    (wi : ∀ i j, Rational.Width (B i j) W) (wu : ∀ i j, Rational.Width (s.out i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width) (bw : (width B).size ≤ (w.env 0).width)
    (wa : ∀ i j, Rational.Width (applyChange B s.out i j) (w.env 0).width) :
    let up := parent+96
    Top.PRule w (code exactInputFront) (frontWrites parent c m d)
      (frontInputs B s parent origin up dir c) (frontStored B s parent c up dir) (inputFee B s.out) := by
  intro up
  let fp := c+2*(m*d)
  let room : MatrixRoom m d := {
    fp := parent, b := origin, u := up, out := c, p := fp, high := (by omega),
    frameEnd := by change parent+96 ≤ c+2*(m*d); omega,
    basisFrame := ⟨ho,Or.inl endB.le⟩, changeFrame := ⟨by dsimp [up]; omega,Or.inr le_rfl⟩,
    outFrame := ⟨by omega,Or.inr (by change parent+96 ≤ c; omega)⟩,
    basisEnd := by dsimp [fp]; omega, changeEnd := by dsimp [fp,up]; omega, outEnd := le_rfl }
  have applied := glueApply w room 1 2 10 18 B s.out (Or.inl (by decide)) (by decide) (by decide) (by decide)
    mh dh pos limit wi wu dot wa
  change Top.PRule w _ (numericalBank ∪ {parent+42,parent+43,parent+48} ∪
    Finset.Ico fp (LLL.limit fp m d) ∪ Finset.Ico c fp) _ _ _ at applied
  dsimp only [applyArgs,room] at applied
  have big : fp+2*(m*d) ≤ SizePass.baseR fp m d ∧ SizePass.baseR fp m d+2*(m*d)=LLL.uBase fp m d ∧ LLL.uBase fp m d+2*(d*d) ≤ LLL.limit fp m d := numericalRoom fp m d
  have cap : fp ≤ LLL.limit fp m d := by omega
  have fpHi : fp<w.hi := lt_of_le_of_lt cap limit
  have wx := Nat.le_mul_of_pos_left (2*W+1) pos
  change Top.PRule w (seqs [code (SlideCalls.matrix 18 0 1),code (SlideMatrices.applyChange 0 1 2 10 18),
    code (SlideWorkspace.basisWidth 0 1 2 79)]) _ _ _ _
  apply Top.beginP
  apply Top.advanceP (glueMatrix w parent 18 0 1 m d c (by omega) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by decide) (by decide) (by decide) mh dh (by omega))
  · unfold frontInputs publishFields; slide_read_sources
  · intro i h; front_bounds
  apply Top.advanceP applied
  · unfold frontInputs publishFields; slide_read_sources
    all_goals first | (apply (park_scalar ..).mpr; simp <;> omega)
                    | (apply park_plane; intro i l r; simp <;> omega)
  · intro i h; dsimp only [fp] at h cap; front_bounds
  apply Top.advanceP (glueWidthParent w B parent 0 1 2 79 origin (by omega) ho (by omega) (by decide) (by decide) (by decide)
    (by decide) mh dh (by omega) (by omega) bw (fun i j => Kern.width_mono (wi i j) (by omega)))
  · unfold frontInputs publishFields; slide_read_sources
    all_goals first | (apply (park_scalar ..).mpr; simp [numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
                    | (apply park_plane; intro i l r; simp [numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
  · intro i h; front_bounds
  apply Top.finishP
  unfold frontStored frontInputs publishFields
  slide_read_sources
  all_goals first | (apply (park_scalar ..).mpr; simp [widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
                  | (apply park_plane; intro i l r; simp [widthWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
