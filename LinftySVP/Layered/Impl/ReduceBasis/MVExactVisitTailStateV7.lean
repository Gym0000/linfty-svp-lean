import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTailGeometryV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactConcreteVisitsV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
set_option maxHeartbeats 1200000

def visitTailParts := visitNumericalParts.tail

def visitTailWrites {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let a := visitPlanesAt p B j
  numericalBank ∪ {fp+12,fp+13,fp+42,fp+43,fp+44,fp+48,fp+49,fp+50} ∪
    Finset.Ico (visitNode p B (j+1)) (reserveTop p B) ∪ Finset.Ico a.returned a.stop ∪
    Finset.Ico (fp+96) (firstScratch fp d)

def visitTailArgs {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let a := visitPlanesAt p B j
  let old := visitInstallLedger B j
  [reg 14 fp,field fp 0 m,field fp 1 d,field fp 2 p,field fp 10 (fp+96),field fp 11 (visitNode p B (j+1)),
   field fp 12 old.1,field fp 13 old.2,field fp 19 a.projected,field fp 22 a.install,field fp 23 a.returned,
   field fp 24 a.lifted,field fp 25 a.reduced,field fp 26 a.combined,field fp 27 a.embedded,
   field fp 40 0,field fp 55 (d-j),SlideMemory.basis p B,change (fp+96) (conditionPrefix B j).out,
   SlideMemory.basis a.projected (visitProjectedBasis B j),change a.install (visitInstalled B j).out]

def visitTailResult {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let s := conditionPrefix B (j+1)
  [change (fp+96) s.out,field fp 12 s.localOps,field fp 13 s.peak]

def visitCarryFields {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let l := visitLayouts B fp (j+1)
  initialControls fp ++ [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 d,field fp 10 (fp+96),
    field fp 11 l.cursor,field fp 14 l.descriptor,field fp 15 l.dataCursor,field fp 16 l.childCount,
    field fp 17 l.changed,field fp 40 0,field fp 41 1,field fp 56 (firstNode (ClosedChunk.order l.chunks)),
    field fp 57 (ClosedChunk.newest l.chunks),field fp 58 (conditionPrefix B (j+1)).calls.length,
    field fp 72 3,field fp 74 5,SlideMemory.basis p B,field fp 55 (d-j),field fp 54 (d-j)]

/-- The new group's durable payload starts at the post-allocation frontier.
This leaves the numerical planes writable during the same visit. -/
def visitTailInput {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (u : Memory) :=
  let fp := p+2*m*d
  let c := visitRecord p B j
  Known (visitTailArgs p B j) u ∧ Known (visitCarryFields p B j) u ∧
  ClosedChunk.Stored 0 (visitLayouts B fp (j+1)).chunks u ∧
  DurableDir (visitWork p B j) c.stop c.directory c.queries u

theorem visitTailExit {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j < d) {u v : Memory} (pre : visitTailInput p B j u) (out : Known (visitTailResult p B j) v)
    (fr : SameOutside (visitTailWrites p B j) u v) :
    beforeVisitDecrement p B j v := by
  let fp := p+2*m*d
  let n := visitNode p B j
  let a := visitPlanesAt p B j
  let c := visitRecord p B j
  let cs := (visitLayouts B fp j).chunks
  have low := (visitLayouts_ok B fp j hj.le).cursor
  change firstScratch fp d ≤ n at low
  have base : fp+96 ≤ firstScratch fp d := Nat.le_add_right ..
  have endB : p+2*(m*d)=fp := by dsimp [fp]; ring
  have planes : TailPlaneOrder a n m d (d-j) c.stop := visitTailPlaneOrder p B j
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,after⟩ := planes
  change a.basis=n+3 at b
  change a.stop ≤ c.stop at after
  have room := (visitLayouts_ok B fp (j+1) (by omega)).ordered
  change ClosedChunk.Ordered (firstScratch fp d) (c::cs) at room
  obtain ⟨prev,_,oldEnd,dir,last⟩ := room
  change ClosedChunk.frontier (firstScratch fp d) cs ≤ n at oldEnd
  have preserved (i : ℕ) (outside : i∉numericalBank) (separate : i < fp+12 ∨ fp+50 < i)
      (notChange : i < fp+96 ∨ firstScratch fp d ≤ i) (before : i < c.stop)
      (apart : i < a.returned ∨ a.stop ≤ i) : v i=u i := by
    apply fr
    change i∉numericalBank ∪ {fp+12,fp+13,fp+42,fp+43,fp+44,fp+48,fp+49,fp+50} ∪
      Finset.Ico c.stop (reserveTop p B) ∪ Finset.Ico a.returned a.stop ∪ Finset.Ico (fp+96) (firstScratch fp d)
    intro hit
    rcases Finset.mem_union.mp hit with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact outside h
          · simp only [Finset.mem_insert,Finset.mem_singleton] at h; omega
        · exact (Nat.not_le_of_gt before) (Finset.mem_Ico.mp h).1
      · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h; omega
    · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h; omega
  have sameLow (i : ℕ) (lo : firstScratch fp d ≤ i) (hi : i < n+3) : v i=u i := by
    apply preserved i (by simp [numericalBank,Face.bankArea]; omega) (by omega) (by omega) (by omega) (by omega)
  have chain : ClosedChunk.Stored 0 (c::cs) v := by
    have prevData : ClosedChunk.Stored 0 (c::cs) u := pre.2.2.1
    change ClosedChunk.Stored c.node cs v ∧ Known (c.words 0) v ∧ DurableDir (c.node+3) c.stop c.directory c.queries v
    refine ⟨ClosedChunk.keep prev prevData.1 (fun i lo hi => sameLow i lo (by omega)),?_,?_⟩
    · have next := prevData.2.1
      change Known [field n 0 0,field n 1 c.directory,field n 2 c.queries.length] u at next
      change Known [field n 0 0,field n 1 c.directory,field n 2 c.queries.length] v
      simp only [known_cons,known_nil,and_true,field,scalar_holds,Nat.add_zero] at next ⊢
      exact ⟨(sameLow _ low (by omega)).trans next.1,(sameLow _ (by omega) (by omega)).trans next.2.1,
        (sameLow _ (by omega) (by omega)).trans next.2.2⟩
    · intro z eq
      apply pre.2.2.2 z
      intro i lo hi
      change a.stop ≤ i at lo
      have eq' := eq i (by change n+3 ≤ i; omega) hi
      exact eq'.trans (preserved i (by simp [numericalBank,Face.bankArea]; omega)
        (by omega) (by omega) hi (by omega))
  have kept : Known (visitCarryFields p B j) v := by
    apply transport _ fr pre.2.1
    simp only [visitCarryFields,initialControls,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
    all_goals change _∉numericalBank ∪ {fp+12,fp+13,fp+42,fp+43,fp+44,fp+48,fp+49,fp+50} ∪
      Finset.Ico c.stop (reserveTop p B) ∪ Finset.Ico a.returned a.stop ∪ Finset.Ico (fp+96) (firstScratch fp d)
    all_goals simp [numericalBank,RegisterBounds.holes,Face.bankArea] <;> dsimp only [fp] at * <;> omega
  obtain ⟨matrix,ops,peak,_⟩ := out
  simp only [visitCarryFields,initialControls,List.cons_append,List.nil_append,known_cons,known_nil,and_true] at kept
  obtain ⟨ptr,k₄,k₅,k₆,k₇,k₈,k₉,rows,rank,origin,count,up,cur,desc,dataP,children,changed,zero,one,
    first,last,total,three,five,basis,guard₁,guard₂⟩ := kept
  refine ⟨?_,⟨guard₁,guard₂,trivial⟩,chain⟩
  simp only [visitStable,initialControls,List.cons_append,List.nil_append,known_cons,known_nil,and_true]
  exact ⟨ptr,k₄,k₅,k₆,k₇,k₈,k₉,rows,rank,origin,count,up,cur,ops,peak,desc,dataP,children,changed,zero,one,
    first,last,total,three,five,basis,matrix⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
