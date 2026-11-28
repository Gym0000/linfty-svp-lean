import LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectFramesV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFeeFramesV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (FullColRank intMatrixRat)

def projectionParts := beforeProjectParts++[SlideMatrices.blockMatrix 0 1 18 40 55 19,SlideMatrices.dual true 0 55 19 20]

def projectionChanges (fp cur last m d r : ℕ) :=
  let a := iterationPlanes cur m d r
  beforeProjectWrites fp cur last m d r ∪ projectWrites fp a.stop (SlideBlock.limit a.stop m d r) a.projected (2*(m*r)) ∪
    projectWrites fp a.stop (SizePass.limit a.stop m r) a.dual (2*(m*r))

def projectionData {m d} (B : Mat m d) (U : Change d) (fp cur r first last : ℕ) :=
  let a := iterationPlanes cur m d r
  let C := applyChange B U
  let P := C5.block C 0 r
  matrixAddresses fp a++[SlideMemory.basis a.basis C,SlideMemory.basis a.projected P,
    SlideMemory.basis a.dual (reverseDual P),field fp 59 cur,field fp 57 cur,field cur 0 0]++linkedFields fp first last cur

local macro "project_keep" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [beforeProjectWrites,projectWrites,numericalBank,RegisterBounds.holes,
    Face.bankArea,matrixHeaderWrites,openWrites,linkWrites,show ctl=256 from rfl,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_Ico,Nat.add_zero,ite_true,ite_false]
   all_goals (try split) <;> simp (config := {failIfUnchanged := false}) only [Finset.mem_singleton,Finset.mem_insert]
   all_goals simp (config := {failIfUnchanged := false}) <;> omega))
local macro "project_read" : tactic => `(tactic|
  (slide_read_sources
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
   all_goals project_keep))

theorem visit_projected {m d} (B : Mat m d) (U : Change d) (p fp cur r first last : ℕ)
    (hp : 257<p) (origin : p+2*(m*d)=fp) (newNode : fp+96+2*(d*d) ≤ cur)
    (prior : last=0 ∨ fp+96+2*(d*d) ≤ last ∧ last+3 ≤ cur) (unit : IsUnit U.det)
    (ad : SlideOracleV2.Admissible B) (inside : r≤d) :
    let C := applyChange B U
    let P := C5.block C 0 r
    PaidRule (code (seqs projectionParts)) (projectionChanges fp cur last m d r)
      (beforeProjectArgs B U p fp cur r first last) (projectionData B U fp cur r first last)
      ((41+(243+(applyFee m d (width B+width (intMatrixRat U))+0)))+
        (SlideShort.blockFee C r+(reverseFee P+0))) := by
  intro C P
  let a := iterationPlanes cur m d r
  have f0 : a.basis=cur+3 := rfl
  have f1 : a.basis+2*(m*d)=a.projected := rfl
  have f2 : a.projected+2*(m*r)=a.dual := rfl
  have f3 : a.dual+2*(m*r) ≤ a.stop := by dsimp [a,iterationPlanes]; omega
  have makeBuffer (x n : ℕ) (lo : fp+96 ≤ x) (up : x+n ≤ a.stop) : Buffer fp a.stop x n :=
    ⟨⟨by omega,Or.inr lo⟩,up⟩
  have rankC : FullColRank C := FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent U unit
  have rankP : FullColRank P := C5.block_rank C rankC 0 r (by omega)
  have early := before_project_uniform B U p fp cur r first last hp origin newNode
    (prior.imp_right (fun h => ⟨by omega,h.2⟩)) (prior.imp_right And.left)
  change PaidRule (seqs (beforeProjectParts.map code)) _ _ (matrixAddresses fp a++[SlideMemory.basis a.basis C,
    field fp 59 cur,field fp 57 cur,field cur 0 0]++linkedFields fp first last cur) _ at early
  have b := block_parent C fp a.stop a.basis a.projected r (by omega) (by omega)
    (makeBuffer _ _ (by omega) (by omega)) (makeBuffer _ _ (by omega) (by omega)) rankC
  have rev := reverse_parent P fp a.stop a.projected a.dual (by omega) (by omega)
    (makeBuffer _ _ (by omega) (by omega)) (makeBuffer _ _ (by omega) f3) rankP
  change PaidRule (SlideLink.before (beforeProjectParts.map code) (seqs [code (SlideMatrices.blockMatrix 0 1 18 40 55 19),
    code (SlideMatrices.dual true 0 55 19 20)])) _ _ _ _
  dsimp only [a] at *
  apply startPaid
  apply advancePaidList early
  · exact fun _ h => h
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply advancePaid b
  · unfold beforeProjectArgs matrixAddresses
    by_cases e : last=0
    all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
    all_goals project_read
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply advancePaid rev
  · unfold beforeProjectArgs matrixAddresses
    by_cases e : last=0
    all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
    all_goals project_read
  · exact Finset.subset_union_right
  apply finishPaid
  dsimp only [projectionData]
  by_cases e : last=0
  all_goals simp only [matrixAddresses,linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
  all_goals project_read

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
