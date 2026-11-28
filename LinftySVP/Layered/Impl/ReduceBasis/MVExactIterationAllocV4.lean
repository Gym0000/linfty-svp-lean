import LinftySVP.Layered.Impl.ReduceBasis.MVExactCommitRunV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProductV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxHeartbeats 1000000

def iterationMatrices : List Text :=
  [SlideCalls.matrix 18 0 1,SlideCalls.matrix 19 0 55,SlideCalls.matrix 20 0 55,
    SlideCalls.matrix 22 55 55,SlideCalls.matrix 23 55 55,SlideCalls.matrix 24 0 55,
    SlideCalls.matrix 25 55 55,SlideCalls.matrix 26 55 55,SlideCalls.matrix 27 1 1]

/-- The nine allocations use the complete rank for C and the embedded change.
The seven middle planes use the current descending rank. -/
structure IterationPlanes where
  basis : ℕ
  projected : ℕ
  dual : ℕ
  install : ℕ
  returned : ℕ
  lifted : ℕ
  reduced : ℕ
  combined : ℕ
  embedded : ℕ
  stop : ℕ

def iterationPlanes (cur m d r : ℕ) : IterationPlanes :=
  let cp := cur+3
  let pp := cp+2*(m*d)
  let dp := pp+2*(m*r)
  let wp := dp+2*(m*r)
  let xp := wp+2*(r*r)
  let yp := xp+2*(r*r)
  let tp := yp+2*(m*r)
  let vp := tp+2*(r*r)
  let ep := vp+2*(r*r)
  ⟨cp,pp,dp,wp,xp,yp,tp,vp,ep,ep+2*(d*d)⟩

def matrixAddresses (fp : ℕ) (a : IterationPlanes) :=
  [field fp 18 a.basis,field fp 19 a.projected,field fp 20 a.dual,field fp 22 a.install,
    field fp 23 a.returned,field fp 24 a.lifted,field fp 25 a.reduced,field fp 26 a.combined,
    field fp 27 a.embedded,field fp 11 a.stop]

def matrixHeaderWrites (fp : ℕ) : Finset ℕ :=
  {152,153,155,fp+11,fp+18,fp+19,fp+20,fp+22,fp+23,fp+24,fp+25,fp+26,fp+27,fp+50}

local macro "allocation_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "allocation_sub" : tactic => `(tactic|
  (intro i h; simp [matrixHeaderWrites] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· allocation_reads); (· allocation_sub)))
theorem iteration_matrices_uniform (parent cur m d r : ℕ) (hp : 257<parent) :
    PaidRule (code (seqs iterationMatrices)) (matrixHeaderWrites parent)
      [reg 14 parent,field parent 0 m,field parent 1 d,field parent 55 r,field parent 11 (cur+3)]
      (matrixAddresses parent (iterationPlanes cur m d r)) 243 := by
  let a := iterationPlanes cur m d r
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs (iterationMatrices.map code)) _ _ _
  apply beginRule
  adv (matrix_parent parent 18 0 1 m d a.basis hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 19 0 55 m r a.projected hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 20 0 55 m r a.dual hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 22 55 55 r r a.install hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 23 55 55 r r a.returned hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 24 0 55 m r a.lifted hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 25 55 55 r r a.reduced hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 26 55 55 r r a.combined hp (by decide) (by decide) (by decide) (by decide))
  adv (matrix_parent parent 27 1 1 d d a.embedded hp (by decide) (by decide) (by decide) (by decide))
  exact finishRule (by unfold matrixAddresses; allocation_reads)

def beforeProjectParts := ConditionProgram.openChunk :: iterationMatrices ++ [SlideMatrices.applyChange 0 1 2 10 18]

def beforeProjectArgs {m d} (B : Mat m d) (U : Change d) (p parent cur r first last : ℕ) :=
  [reg 14 parent,field parent 0 m,field parent 1 d,field parent 55 r,field parent 2 p,
    field parent 10 (parent+96),field parent 11 cur,field parent 40 0,field parent 56 first,field parent 57 last,
    SlideMemory.basis p B,SlideMemory.change (parent+96) U]

def beforeProjectWrites (parent cur last m d r : ℕ) :=
  let a := iterationPlanes cur m d r
  openWrites parent last cur ∪ matrixHeaderWrites parent ∪ numericalBank ∪
    {parent+42,parent+43,parent+48} ∪ Finset.Ico a.stop (LLL.limit a.stop m d) ∪ Finset.Ico a.basis a.projected


theorem before_project_uniform {m d} (B : Mat m d) (U : Change d) (p parent cur r first last : ℕ)
    (hp : 257 < p) (endB : p+2*(m*d)=parent) (newNode : parent+96+2*(d*d) ≤ cur)
    (prior : last=0 ∨ parent+96 ≤ last ∧ last+3 ≤ cur) (apartChange : last=0 ∨ parent+96+2*(d*d) ≤ last) :
    let a := iterationPlanes cur m d r
    PaidRule (code (seqs beforeProjectParts)) (beforeProjectWrites parent cur last m d r)
      (beforeProjectArgs B U p parent cur r first last)
      ((matrixAddresses parent a)++[SlideMemory.basis a.basis (C5.applyChange B U),field parent 59 cur,
        field parent 57 cur,field cur 0 0]++linkedFields parent first last cur)
      (41+(243+(applyFee m d (width B+width (FasterSVP.GDD26.intMatrixRat U))+0))) := by
  intro a
  have beginAt : a.basis=cur+3 := rfl
  have writeEnd : a.basis+2*(m*d)=a.projected := rfl
  have endArena : a.projected ≤ a.stop := by dsimp [a,iterationPlanes]; omega
  let l : MatrixRoom m d := {
    fp := parent, b := p, u := parent+96, out := a.basis, p := a.stop, high := (by omega),
    frameEnd := by change parent+96 ≤ a.stop; omega,
    basisFrame := ⟨hp,Or.inl endB.le⟩,changeFrame := ⟨by omega,Or.inr le_rfl⟩,
    outFrame := ⟨by omega,Or.inr (by change parent+96 ≤ a.basis; omega)⟩,
    basisEnd := by omega,changeEnd := by omega,outEnd := by omega }
  have run := apply_parent l 1 2 10 18 B U (Or.inl (by decide)) (by decide) (by decide) (by decide)
  change PaidRule _ (numericalBank ∪ {parent+42,parent+43,parent+48} ∪ Finset.Ico a.stop (LLL.limit a.stop m d) ∪
    Finset.Ico a.basis (a.basis+2*(m*d))) [reg 14 parent,field parent 0 m,field parent 1 d,field parent 2 p,
    field parent 10 (parent+96),field parent 18 a.basis,field parent 11 a.stop,SlideMemory.basis p B,SlideMemory.change (parent+96) U]
    [SlideMemory.basis a.basis (C5.applyChange B U)] _ at run
  rw [writeEnd] at run
  let ms := iterationMatrices.map code
  have mat : PaidRule (seqs ms) _ _ _ _ := iteration_matrices_uniform parent cur m d r (by omega)
  change PaidRule (.seq (code ConditionProgram.openChunk) (SlideLink.before ms (seqs [code (SlideMatrices.applyChange 0 1 2 10 18)]))) _ _ _ _
  apply startPaid
  apply advancePaid (open_chunk_uniform parent first last cur (by omega) (by omega) (prior.imp_right fun h => ⟨h.1,by omega⟩))
  · unfold beforeProjectArgs; slide_read_sources
  · intro i h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  apply advancePaidList mat
  · unfold beforeProjectArgs; slide_read_sources
    all_goals apply (park_scalar ..).mpr <;> by_cases e : last=0 <;> simp [openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega
  · intro i h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
  apply advancePaid run
  · unfold beforeProjectArgs matrixAddresses; slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; by_cases e : last=0 <;> simp [matrixHeaderWrites,openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega)
      | (apply park_plane; intro i lo hi; by_cases e : last=0 <;> simp [matrixHeaderWrites,openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega)
  · intro i h
    change i∈(_ ∪ _ ∪ numericalBank ∪ _ ∪ _ ∪ _) 
    simp only [Finset.mem_union] at h ⊢
    tauto
  apply finishPaid
  by_cases empty : last=0
  all_goals simp only [matrixAddresses,linkedFields,empty,if_true,if_false,List.cons_append,List.nil_append]
  all_goals slide_read_sources
  all_goals apply (park_scalar ..).mpr <;>
    simp [matrixHeaderWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
