import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxHeartbeats 1600000

def visitGateData {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let a := visitPlanesAt p B j
  initialControls fp ++ [field fp 0 m,field fp 55 (d-j),field fp 20 a.dual,
    field fp 11 a.stop,field fp 40 0,field fp 72 3,field fp 74 5,SlideMemory.basis a.dual (visitDual B j)]

def visitMeasureInput {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let s := conditionPrefix B j
  [reg 14 fp,field fp 12 s.localOps,field fp 13 s.peak]++
    (firstMeters B s.out p fp (visitNode p B j) (d-j)).flatMap (parentTermArgs fp)

local macro "project_sets" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [projectionChanges,beforeProjectWrites,projectWrites,
    openWrites,linkWrites,matrixHeaderWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    iterationPlanes,show ctl=256 from rfl,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Ico,
    Finset.mem_insert,Finset.mem_singleton,Nat.add_zero,ite_true,ite_false]
   all_goals (try split) <;> simp (config := {failIfUnchanged := false}) <;> omega))

theorem projected_route_words {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {v : Memory} (entry : afterVisitProjection p B j v) :
    Known (visitMeasureInput p B j++visitGateData p B j) v := by
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let s := conditionPrefix B j
  let last := ClosedChunk.newest l.chunks
  have endB : p+2*(m*d)=fp := by dsimp [fp]; ring
  have room := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ l.cursor at room
  have prior := visit_prior p B hj
  change last=0 ∨ fp+96+2*(d*d)≤last ∧ last+3≤l.cursor at prior
  obtain ⟨out,u,pre,fr⟩ := entry
  let old := visitFields B s p fp d j l
  have initial : Journal.At (.entry old) u := fun _ mem => known_of_mem pre.1 mem
  change SameOutside (projectionChanges fp l.cursor last m d (d-j)) u v at fr
  change Known (projectionData B s.out fp l.cursor (d-j) (firstNode (ClosedChunk.order l.chunks)) last) v at out
  change Known (([reg 14 fp,field fp 12 s.localOps,field fp 13 s.peak]++
    (firstMeters B s.out p fp l.cursor (d-j)).flatMap (parentTermArgs fp))++
    initialControls fp++[field fp 0 m,field fp 55 (d-j),field fp 20 (iterationPlanes l.cursor m d (d-j)).dual,
      field fp 11 (iterationPlanes l.cursor m d (d-j)).stop,field fp 40 0,field fp 72 3,field fp 74 5,
      SlideMemory.basis (iterationPlanes l.cursor m d (d-j)).dual (visitDual B j)]) v
  apply Journal.read (Journal.record initial fr out)
  simp only [old,visitFields,firstMeters,parentTermArgs,initialControls,projectionData,matrixAddresses,
    visitDual,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_assoc,min_self]
  by_cases e : last=0
  all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
  all_goals slide_read_sources
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
  all_goals project_sets

theorem projected_pending_chunk {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {v : Memory} (entry : afterVisitProjection p B j v) :
    let fp := p+2*m*d
    let l := visitLayouts B fp j
    pendingChunk fp l.cursor l.chunks v := by
  intro fp l
  let floor := firstScratch fp d
  let last := ClosedChunk.newest l.chunks
  let first := firstNode (ClosedChunk.order l.chunks)
  let s := conditionPrefix B j
  let n := l.cursor
  have ok := visitLayouts_ok B fp j hj.le
  change VisitOK B fp j l at ok
  have low : fp+96≤floor := Nat.le_add_right ..
  have room : floor≤n := ok.cursor
  obtain ⟨out,u,pre,fr⟩ := entry
  change SameOutside (projectionChanges fp n last m d (d-j)) u v at fr
  change Known (projectionData B s.out fp n (d-j) first last) v at out
  have parent : (field fp 59 n).Holds v :=
    known_of_mem out (by simp [projectionData])
  have nilLink : (field n 0 0).Holds v := known_of_mem out (by simp [projectionData])
  have count : (field fp 58 s.calls.length).Holds u := known_of_mem pre.1 (by simp [visitFields,fp,s])
  have prior := visit_prior p B hj
  change last=0 ∨ floor≤last ∧ last+3≤n at prior
  have free (i : ℕ) (good : i=fp+58 ∨ (floor ≤ i ∧ i<n ∧ i≠last)) : v i=u i := by
    apply fr; project_sets
  refine ⟨(scalar_holds ..).mp parent,?_,?_,?_⟩
  · change v (fp+58)=_
    rw [free _ (Or.inl rfl),ok.history]
    exact (scalar_holds ..).mp count
  · simpa [field,scalar_holds,n] using nilLink
  have ord := ok.ordered
  have front := ok.frontier
  have stored : ClosedChunk.Stored 0 l.chunks u := pre.2
  cases e : l.chunks with
  | nil => trivial
  | cons c cs =>
    rw [e] at ord front stored
    change c.stop≤n at front
    have key : last=c.node := by simp [last,e,ClosedChunk.newest]
    have before := stored.2.1
    obtain ⟨old,lo,gap,dir,endAt⟩ := ord
    have nz : last≠0 := by omega
    have link : (field last 0 n).Holds v := known_of_mem out (by simp [projectionData,linkedFields,nz])
    have same (i : ℕ) (li : floor ≤ i) (ri : i<n) (ne : i≠c.node) := free i (Or.inr ⟨li,ri,key ▸ ne⟩)
    refine ⟨ClosedChunk.keep old stored.1 (fun i l' r' => same i l' (by omega) (by omega)),?_,
      DurableDir.keep stored.2.2 (fun i l' r' => same i (by omega) (by omega) (by omega))⟩
    simp [Chunk.words,SlideMemory.Known,field] at before ⊢
    exact ⟨(by simpa only [field,scalar_holds,Nat.add_zero,key] using link),(same _ (by omega) (by omega) (by omega)).trans before.2.1,
      (same _ (by omega) (by omega) (by omega)).trans before.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
