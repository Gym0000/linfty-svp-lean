import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFramesV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitAllowanceV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def visitStable {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp (j+1)
  let s := conditionPrefix B (j+1)
  initialControls fp ++ [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 d,
    field fp 10 (fp+96),field fp 11 l.cursor,field fp 12 s.localOps,field fp 13 s.peak,
    field fp 14 l.descriptor,field fp 15 l.dataCursor,field fp 16 l.childCount,field fp 17 l.changed,
    field fp 40 0,field fp 41 1,field fp 56 (firstNode (ClosedChunk.order l.chunks)),
    field fp 57 (ClosedChunk.newest l.chunks),field fp 58 s.calls.length,field fp 72 3,field fp 74 5,
    SlideMemory.basis p B,SlideMemory.change (fp+96) s.out]

def beforeVisitDecrement {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (u : Memory) :=
  let fp := p+2*m*d
  let r := d-j
  Known (visitStable p B j) u ∧ Known [field fp 55 r,field fp 54 r] u ∧
    ClosedChunk.Stored 0 (visitLayouts B fp (j+1)).chunks u

theorem visit_finish_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    Top.PFrag w (code (seqs decrementParts)) (visitArea p B)
      (beforeVisitDecrement p B j) (iterationInput p B d (j+1)) 31 := by
  let fp := p+2*m*d
  let l := visitLayouts B fp (j+1)
  let r := d-j
  have planeEnd : p+2*(m*d)=p+2*m*d := by ring
  have height : reserveTop p B≤w.hi := fit.1
  obtain ⟨base,fresh,top,dim⟩ := visit_frame_room p B hp ad hj
  change fp+96≤visitNode p B j at base
  have rankTop : r<w.hi := by dsimp [r]; omega
  intro u h
  obtain ⟨old,guards,chain⟩ := h
  have regs : Known [reg 14 fp,field fp 55 r,field fp 54 r,field fp 41 1] u := by
    exact ⟨known_of_mem old (by simp [visitStable,fp,initialControls]),guards.1,guards.2.1,
      known_of_mem old (by simp [visitStable,fp]),trivial⟩
  obtain ⟨v,k,st,bill,fr,out⟩ := (decrement_visit_in w fp r r (by (dsimp [fp]; omega)) (by omega) rankTop rankTop) u regs
  refine ⟨v,k,st,bill,fr.mono ((visit_control_areas p B hp ad hj).2.1),?_,ClosedChunk.keep (visitLayouts_ok B fp (j+1) (by omega)).ordered chain ?_⟩
  · have kept : Known (visitStable p B j) v := by
      apply transport _ fr old
      simp only [visitStable,initialControls,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first
        | (apply (park_scalar ..).mpr; simp [decrementWrites,fp,show ctl=256 from rfl] <;> omega)
        | (apply park_plane; intro i lo hi; simp [decrementWrites,fp,show ctl=256 from rfl] <;> omega)
    change Known (visitFields B (conditionPrefix B (j+1)) p fp d (j+1) l) v
    simp only [visitFields,visitStable,initialControls,List.cons_append,List.nil_append,known_cons,
      known_nil,and_true,min_self,l,fp,r,Nat.sub_sub] at kept out ⊢
    obtain ⟨ptr,k4,k5,k6,k7,k8,k9,rows,rank,origin,count,up,cur,ops,pk,desc,dataP,
      children,changed,zero,one,first,last,total,three,five,basis,changeM⟩ := kept
    exact ⟨ptr,k4,k5,k6,k7,k8,k9,rows,rank,origin,count,up,cur,ops,pk,desc,dataP,
      children,changed,zero,one,out.1,out.2.1,out.2.2,first,last,total,three,five,basis,changeM⟩
  · intro i lo _
    change fp+96+2*(d*d) ≤ i at lo
    exact fr i (by simp [decrementWrites,show ctl=256 from rfl] <;> omega)

def routeParts := [firstFeeText,ConditionProgram.halfRank,SlideWorkspace.get 55 161,block Condition.routeOps]
def armText : Text := .ifPos 150 (code (ConditionProgram.longCall Mapped.basicCode))
  (code (ConditionProgram.shortCall Mapped.basicCode))
def visitNumericalParts := [SlideCalls.invoke SlideProgram.install [(0,0),(1,55),(2,20),(4,21),(10,22)],
  SlideMatrices.returnDual 55 22 23,SlideMatrices.applyChange 0 55 19 23 24,secondFeeText,
  SlideMatrices.lll 0 55 24 25,SlideMatrices.combine 55 23 25 26,SlideMatrices.embedCombine 1 10 40 55 26 27,
  SlideMatrices.tidy 0 1 2 27 10]

def projectionFee {m d} (B : Mat m d) (j : ℕ) :=
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let P := C5.block C 0 (d-j)
  41+(243+(applyFee m d (width B+width (FasterSVP.GDD26.intMatrixRat U))+0))+
    (SlideShort.blockFee C (d-j)+(reverseFee P+0))

def visitProjectionInput {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  beforeProjectArgs B (conditionPrefix B j).out p fp l.cursor (d-j)
    (firstNode (ClosedChunk.order l.chunks)) (ClosedChunk.newest l.chunks)

def afterVisitProjection {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (v : Memory) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let last := ClosedChunk.newest l.chunks
  Known (projectionData B (conditionPrefix B j).out fp l.cursor (d-j)
    (firstNode (ClosedChunk.order l.chunks)) last) v ∧
  ∃ u, iterationInput p B d j u ∧ SameOutside (projectionChanges fp l.cursor last m d (d-j)) u v

theorem visitProjectionEntry {m d p j} {B : Mat m d} {u : Memory}
    (h : iterationInput p B d j u) : Known (visitProjectionInput p B j) u := by
  apply known_of_subset _ h.1
  intro x mem
  simp only [visitProjectionInput,beforeProjectArgs,visitFields,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,initialControls] at mem ⊢
  tauto

/-- The narrow projection frame retains the old caller and history as well as
the three physical planes. Only safety is needed for these kernels in w. -/
theorem visit_projection_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window)
    (safe : ExecutesIn w (code (seqs projectionParts)) (iterationInput p B d j)) :
    Top.PFrag w (code (seqs projectionParts)) (visitArea p B)
      (iterationInput p B d j) (afterVisitProjection p B j) (projectionFee B j) := by
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let U := (conditionPrefix B j).out
  let last := ClosedChunk.newest l.chunks
  have paid := visit_projected B U p fp l.cursor (d-j) (firstNode (ClosedChunk.order l.chunks))
    last hp (by dsimp [fp]; ring) ((visitLayouts_ok B fp j hj.le).cursor) (visit_prior p B hj) (prefix_unit B j) ad (Nat.sub_le ..)
  intro u h
  obtain ⟨v,k,st⟩ := safe u h
  obtain ⟨b,go⟩ := paid
  obtain ⟨v',k',other,bill,fr,out⟩ := go b.window b.fits_window u (visitProjectionEntry h)
  obtain rfl : v=v' := uniqueMemory st other
  exact ⟨v,k,st,(unique_steps st other).le.trans bill,fr.mono (projection_area_reserved p B hp ad hj),
    out,u,h,fr⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
