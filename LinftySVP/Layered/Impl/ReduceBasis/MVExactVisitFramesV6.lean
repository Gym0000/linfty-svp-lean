import LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectVisitV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitChildrenV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveKernels
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommitV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

abbrev visitArea {m d} (p : ℕ) (B : Mat m d) := (prefixArea (p+2*m*d) (reserveStar.layout p B)).cells

theorem visit_frame_room {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let node := visitNode p B j
    let cur := visitWork p B j
    fp+96≤node ∧ node+3≤cur ∧ cur+3<reserveTop p B ∧ d<reserveTop p B := by
  intro fp node cur
  have start := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ node at start
  have f := visit_work_fresh p B j
  have room := reserve_visit_work_room p B ad hp hj
  have seven := reserve_slice_seven m d (width B)
  have sq : d≤d*d := Nat.le_mul_of_pos_right d ad.positive
  change node+3≤cur at f
  change cur+9*_ ≤ reserveTop p B at room
  omega

theorem visit_buffer {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let a := iterationPlanes (visitNode p B j) m d (d-j)
    Buffer fp (visitWork p B j) a.dual (2*(m*(d-j))) := by
  intro fp a
  have start := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at start
  simp only [a,iterationPlanes,visitWork]
  exact ⟨⟨by omega,Or.inr (by change fp+96≤_; omega)⟩,by omega⟩

theorem visit_prior {m d} (p : ℕ) (B : Mat m d) {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let l := visitLayouts B fp j
    let last := ClosedChunk.newest l.chunks
    last=0 ∨ firstScratch fp d≤last ∧ last+3≤l.cursor := by
  intro fp l last
  have ok := visitLayouts_ok B fp j hj.le
  change VisitOK B fp j l at ok
  have ord := ok.ordered
  have front := ok.frontier
  cases e : l.chunks with
  | nil => left; simp [last,e,ClosedChunk.newest]
  | cons c cs =>
    rw [e] at ord front
    change c.stop≤l.cursor at front
    obtain ⟨_,base,_,space,lastCell⟩ := ord
    right
    change firstScratch fp d ≤ ClosedChunk.newest l.chunks ∧ ClosedChunk.newest l.chunks+3≤l.cursor
    rw [e]; exact ⟨base,by change c.node+3≤l.cursor; omega⟩

theorem projection_area_reserved {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let l := visitLayouts B fp j
    projectionChanges fp l.cursor (ClosedChunk.newest l.chunks) m d (d-j) ⊆ visitArea p B := by
  intro fp l
  let cur := visitWork p B j
  let r := d-j
  let a := iterationPlanes l.cursor m d r
  have room := visit_frame_room p B hp ad hj
  change fp+96≤l.cursor ∧ l.cursor+3≤cur ∧ cur+3<reserveTop p B ∧ _ at room
  have prior := visit_prior p B hj
  change ClosedChunk.newest l.chunks=0 ∨ fp+96+2*(d*d)≤ClosedChunk.newest l.chunks ∧ ClosedChunk.newest l.chunks+3≤l.cursor at prior
  have b := reserve_visit_kernels p B ad hp hj (q := cur) (Or.inl rfl) (u := m) (v := d) (k := r)
    (by omega) (by omega) (by dsimp [r]; omega)
  have rev := reserve_visit_kernels p B ad hp hj (q := cur) (Or.inl rfl) (u := m) (v := r) (k := r)
    (by omega) (by dsimp [r]; omega) (by dsimp [r]; omega)
  have ll := Kern3.limit_le b.1
  have dualHi : SizePass.limit cur m r≤reserveTop p B := by
    have := Kern3.limit_le rev.1
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase at this
    omega
  have st : a.stop=cur := rfl
  intro i h
  change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  change i∈beforeProjectWrites fp l.cursor (ClosedChunk.newest l.chunks) m d r ∪
    projectWrites fp a.stop (SlideBlock.limit a.stop m d r) a.projected (2*(m*r)) ∪
    projectWrites fp a.stop (SizePass.limit a.stop m r) a.dual (2*(m*r)) at h
  dsimp only [beforeProjectWrites,projectWrites,a,iterationPlanes] at h
  dsimp only [cur,visitWork,visitNode,fp] at st
  change (iterationPlanes l.cursor m d r).stop=cur at st
  dsimp only [iterationPlanes] at st
  rw [st] at h
  simp only [openWrites,linkWrites,matrixHeaderWrites,numericalBank,Face.bankArea,show ctl=256 from rfl,
    Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢
  split at h <;> simp only [Finset.mem_singleton] at h <;> omega

theorem visit_control_areas {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let node := visitNode p B j
    closeWrites fp node ⊆ visitArea p B ∧ decrementWrites fp ⊆ visitArea p B ∧ ctl∈visitArea p B := by
  intro fp node
  obtain ⟨base,lo,hi,_⟩ := visit_frame_room p B hp ad hj
  change fp+96≤node at base
  change node+3≤_ at lo
  change _ ∧ _ ∧ ctl∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  refine ⟨?_,?_,Finset.mem_union_left _ (by decide)⟩
  all_goals intro i h; change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  all_goals simp only [closeWrites,decrementWrites,show ctl=256 from rfl,Face.bankArea,Finset.mem_insert,
    Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico] at h ⊢; omega

theorem visit_arm_areas {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let fp := p+2*m*d
    let cur := visitWork p B j
    smallBranchArea fp cur m (d-j) ⊆ visitArea p B ∧ longBranchArea (visitDual B j) fp cur ⊆ visitArea p B := by
  intro fp cur
  let r := d-j
  let q := askWork cur m r
  let D := visitDual B j
  obtain ⟨base,f,hi,_⟩ := visit_frame_room p B hp ad hj
  change fp+96≤visitNode p B j at base
  change visitNode p B j+3≤cur at f
  change cur+3<reserveTop p B at hi
  have lo := Mapped.basic_heap (p := q) (m := m) (d := r)
  have room := reserve_small_frame p B ad hp hj
  have qe : q+2*(m*r)≤Mapped.frame q m r := by
    dsimp only [Mapped.frame,BasicPreparation.scratch,LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,
      SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
    omega
  change Mapped.frame q m r+64*2^r*(m+r+2)^2≤reserveTop p B at room
  have arena := SlideOracleV2.basic_heap_bound q m r
  have st := (reserve_short_budget p B ad hp hj).1
  change (shortBudget (cur+7) D).top≤reserveTop p B at st
  have limit := Kern3.gramLimit_le (reserve_visit_kernels p B ad hp hj (q := cur) (Or.inl rfl)
    (u := m) (v := r) (k := 0) (by omega) (by dsimp [r]; omega) (by omega)).1
  have newer := reserve_visit_work_room p B ad hp hj
  change cur+9*reserveSlice m d (width B) ≤ reserveTop p B at newer
  have alloc := reserve_local_cells m d (width B)
  have mapRoom : SlidePort.changeBase (cur+7) m r ≤ reserveTop p B := by
    have prod : m*r ≤ (m+d+2)*(m+d+2) := Nat.mul_le_mul (by omega) (by dsimp [r]; omega)
    unfold SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords
    have sq : 104+2*((m+d+2)*(m+d+2)) ≤ 1024*(m+d+2)^4 := by ring_nf; omega
    omega
  have qEq : q=cur+5+(2*(m*r)+r) := by unfold q askWork; omega
  change smallBranchArea fp cur m r ⊆ visitArea p B ∧ longBranchArea D fp cur ⊆ visitArea p B
  constructor
  all_goals intro i h; change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  · change i∈entryChanges fp cur m r ∪ (Mapped.basicArea q m r).cells ∪ smallRestChanges fp cur r at h
    simp only [entryChanges,smallSetupWrites,askPreparedWrites,MVTrace.Area.cells,smallRestChanges,
      queryAfterWrites,smallCopyWrites,SlideQuery.setupCells,MV.cursors,SlideQuery.copyWrites,numericalBank,
      smallCommitChanges,commitWrites,SlideQuery.recordCells,Face.bankArea,show ctl=256 from rfl,
      Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢
    change askWork cur m r=_ at qEq
    omega
  · simp only [longBranchArea,longOpeningWrites,volumeWrites,layoutWrites,prepareWrites,afterShortWrites,
      receiveHeadWrites,restoreWrites,receiveWrites,numericalBank,Face.bankArea,show ctl=256 from rfl,
      Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢
    dsimp only [r] at limit mapRoom
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
