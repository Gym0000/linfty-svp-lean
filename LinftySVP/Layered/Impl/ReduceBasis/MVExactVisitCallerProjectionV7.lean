import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallJoinV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRouteV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitProjectionV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxHeartbeats 1300000

def visitPersistentFields {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let c := visitRecord p B j
  let a := visitPlanesAt p B j
  [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 d,field fp 10 (fp+96),
   field fp 17 l.changed,field fp 40 0,field fp 41 1,field fp 56 (firstNode (ClosedChunk.order (c::l.chunks))),
   field fp 57 c.node,field fp 72 3,field fp 74 5,field fp 55 (d-j),field fp 54 (d-j),
   field fp 19 a.projected,field fp 20 a.dual,field fp 22 a.install,field fp 23 a.returned,field fp 24 a.lifted,
   field fp 25 a.reduced,field fp 26 a.combined,field fp 27 a.embedded,SlideMemory.basis p B,
   SlideMemory.basis a.projected (visitProjectedBasis B j),SlideMemory.basis a.dual (visitDual B j),
   change (fp+96) (conditionPrefix B j).out]

def visitHistoryFields {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  [field fp 14 l.descriptor,field fp 15 l.dataCursor,field fp 16 l.childCount]

private theorem first_after {cs : List ClosedChunk} {floor : ℕ} (c : ClosedChunk) (high : 0<floor)
    (ord : ClosedChunk.Ordered floor cs) : firstNode (ClosedChunk.order (c::cs)) =
      (if ClosedChunk.newest cs=0 then c.node else firstNode (ClosedChunk.order cs)) := by
  cases cs with
  | nil => rfl
  | cons t ts =>
    have pos : t.node≠0 := by have := ord.2.1; omega
    simp only [ClosedChunk.newest,pos,ite_false,ClosedChunk.order,List.map_cons,List.reverse_cons]
    generalize (List.map ClosedChunk.toChunk ts).reverse = xs
    cases xs <;> rfl

local macro "project_keep" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [projectionChanges,beforeProjectWrites,projectWrites,
    matrixHeaderWrites,openWrites,linkWrites,numericalBank,RegisterBounds.holes,Face.bankArea,
    show ctl=256 from rfl,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
    iterationPlanes,Nat.add_zero,ite_true,ite_false]
   all_goals (try split) <;> simp (config := {failIfUnchanged := false}) <;> omega))

theorem visitProjectedCarry {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {v : Memory} (proj : afterVisitProjection p B j v) :
    Known (visitPersistentFields p B j++visitHistoryFields p B j) v := by
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let c := visitRecord p B j
  let s := conditionPrefix B j
  let last := ClosedChunk.newest l.chunks
  have endB : p+2*(m*d)=fp := by dsimp [fp]; ring
  have ok := visitLayouts_ok B fp j hj.le
  have room : fp+96+2*(d*d)≤l.cursor := ok.cursor
  have prior := visit_prior p B hj
  change last=0 ∨ fp+96+2*(d*d)≤last ∧ last+3≤l.cursor at prior
  have first : firstNode (ClosedChunk.order (c::l.chunks))=(if last=0 then c.node else firstNode (ClosedChunk.order l.chunks)) :=
    first_after c (show 0<firstScratch fp d by unfold firstScratch; omega) ok.ordered
  have node : c.node=l.cursor := rfl
  obtain ⟨out,u,pre,fr⟩ := proj
  let xs := visitFields B s p fp d j l
  have init : Journal.At (.entry xs) u := fun _ h => known_of_mem pre.1 h
  change SameOutside (projectionChanges fp l.cursor last m d (d-j)) u v at fr
  change Known (projectionData B s.out fp l.cursor (d-j) (firstNode (ClosedChunk.order l.chunks)) last) v at out
  apply Journal.read (Journal.record init fr out)
  change Journal.Reads _ ([field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 d,field fp 10 (fp+96),
    field fp 17 l.changed,field fp 40 0,field fp 41 1,field fp 56 (firstNode (ClosedChunk.order (c::l.chunks))),
    field fp 57 c.node,field fp 72 3,field fp 74 5,field fp 55 (d-j),field fp 54 (d-j),
    field fp 19 _,field fp 20 _,field fp 22 _,field fp 23 _,field fp 24 _,field fp 25 _,field fp 26 _,field fp 27 _,
    SlideMemory.basis p B,SlideMemory.basis _ (visitProjectedBasis B j),SlideMemory.basis _ (visitDual B j),
    change (fp+96) s.out]++[field fp 14 l.descriptor,field fp 15 l.dataCursor,field fp 16 l.childCount])
  rw [first,node]
  by_cases empty : last=0
  all_goals simp only [xs,visitFields,initialControls,projectionData,matrixAddresses,visitPlanesAt,visitProjectedBasis,
    visitDual,min_self,linkedFields,show ClosedChunk.newest l.chunks=last from rfl,empty,ite_true,ite_false,
    List.cons_append,List.nil_append,List.append_assoc]
  all_goals slide_read_sources
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
  all_goals project_keep

/-- Follow the five measured planes and the real branch test in the caller
window. The carry comes from their narrow write sets on that same run. -/
theorem visitGateWithCarry {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) {u : Memory} (input : iterationInput p B d j u) :
    ∃ v k, Steps w (.seq (code (seqs projectionParts)) (code (seqs routeParts))) u v k ∧
      VisitGate p B j v ∧ Known (visitPersistentFields p B j++visitHistoryFields p B j) v := by
  let fp := p+2*m*d
  let r := d-j
  have start := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at start
  have bound := visit_frame_room p B hp ad hj
  have top : reserveTop p B ≤ w.hi := fit.1
  have sq := Nat.le_mul_self d
  have eq : p+2*(m*d)=fp := by dsimp only [fp]; ring
  obtain ⟨y,i,pr,_,_,proj⟩ := visit_projection_in p B hp ad hj w (visitProjection p B hp ad hj w fit) u input
  obtain ⟨z,k,route,_,_,gate⟩ := visit_route_in p B hp ad hj w fit y proj
  obtain ⟨a,f,fee,_,small,_⟩ := visit_first_fee_in p B hp ad hj w fit y (((known_append ..).mp (projected_route_words p B hp hj proj)).1)
  have prevRegs : Known [reg 14 fp,field fp 55 r] y := by
    apply known_of_subset _ (((known_append ..).mp (projected_route_words p B hp hj proj)).2)
    intro x hx; rcases List.mem_cons.mp hx with rfl|h
    · simp [visitGateData,initialControls,fp]
    · obtain rfl := List.mem_singleton.mp h; simp [visitGateData,r,fp]
  have regs : Known [reg 14 fp,field fp 55 r] a := by
    apply transport _ small prevRegs
    change Safe (parentFeeWrites fp) [reg 14 fp,field fp 55 r]
    simp [safe_cons,safe_nil,park_scalar,parentFeeWrites,termWrites,ledgerChanges,numericalBank,
      RegisterBounds.holes,Face.bankArea,reg,field] <;> omega
  obtain ⟨v,e,test,_,localFr,_⟩ := visit_route_head_in w fp r (by (dsimp [fp]; omega)) (by omega) (by (dsimp only [r]; omega)) a regs
  obtain rfl : z=v := uniqueMemory route (fee.seq test)
  have fr : SameOutside (parentFeeWrites fp ∪ routeWrites fp) y z :=
    (small.mono Finset.subset_union_left).trans (localFr.mono Finset.subset_union_right)
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉,_⟩ := visitTailPlaneOrder p B j
  refine ⟨z,_,pr.seq route,gate,transport ?_ fr (visitProjectedCarry p B hp hj proj)⟩
  simp only [visitPersistentFields,visitHistoryFields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
  repeat' apply And.intro
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo up)
  all_goals simp [parentFeeWrites,termWrites,ledgerChanges,numericalBank,Face.bankArea,routeWrites,fp] <;> dsimp only [fp] at * <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
