import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFoldV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactIterationAllocV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallOracleV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactLongCallV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open private C5.matRead from LinftySVP.Layered.Proofs.C5.Slide

def visitDual {m d} (B : Mat m d) (j : ℕ) : Mat m (d-j) :=
  reverseDual (C5.block (applyChange B (conditionPrefix B j).out) 0 (d-j))

def childRun {m r} (D : Mat m r) : Run (Coeff r) :=
  if r < 4 then query (@basicMV) D else shortVia (@basicMV) D (half r)

theorem visit_calls {m d} (B : Mat m d) {j : ℕ} (hj : j < d) :
    (conditionPrefix B (j+1)).calls =
      (conditionPrefix B j).calls ++ (childRun (visitDual B j)).calls := by
  rw [prefix_succ B j hj, SlideHistory.bind_calls]
  by_cases small : d-j < 4 <;> simp only [conditionAt, C5.matRead, small, ↓reduceIte, SlideHistory.bind_calls, SlideHistory.install_calls,
    LLL.calls_nil, SlideHistory.tidy_calls, C5.arithmetic, List.nil_append, List.append_nil,
    visitDual, childRun]

/-- The parent retains the descriptor group only up to the next free word.
The temporary workspace above it is available to the following install. -/
def visitChunk {m r} (D : Mat m r) (node cur : ℕ) : ClosedChunk :=
  let child := cur+7
  let dir := if r < 4 then cur else SlidePort.descBase child m r
  let stop := if r < 4 then askWork cur m r else SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia
  ⟨⟨node,dir,(childRun D).calls⟩,stop⟩

theorem visitChunk_room {m r} (D : Mat m r) (node cur : ℕ) (hn : node+3 ≤ cur) :
    let c := visitChunk D node cur
    node+3 ≤ c.directory ∧ c.directory+5*c.queries.length ≤ c.stop := by
  intro c
  by_cases h : r < 4
  · simp [c, visitChunk, childRun, h, query, askWork, hn]
  · have lim := (SlidePort.shape (@basicMV) (Mapped.shortArgs D) .shortVia).count
    change (shortVia (@basicMV) D (half r)).calls.length ≤ _ at lim
    simp only [c, visitChunk, childRun, h, ite_false, SlidePort.scratchBase, SlidePort.dataBase]
    constructor
    · unfold SlidePort.descBase SlidePort.outputBase SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase
      omega
    · omega

def nextVisit {m d} (B : Mat m d) (j : ℕ) (l : VisitLayout) : VisitLayout :=
  let r := d-j
  let cur := (iterationPlanes l.cursor m d r).stop
  let c := visitChunk (visitDual B j) l.cursor cur
  ⟨c.stop, if r<4 then cur+5 else l.descriptor, if r<4 then askWork cur m r else l.dataCursor,
    if r<4 then 1 else l.childCount, l.changed, c::l.chunks⟩

def visitLayouts {m d} (B : Mat m d) (fp : ℕ) : ℕ → VisitLayout
  | 0 => firstVisit fp d
  | j+1 => nextVisit B j (visitLayouts B fp j)

theorem nextVisit_ok {m d fp j} (B : Mat m d) {l : VisitLayout} (hj : j<d) (h : VisitOK B fp j l) :
    VisitOK B fp (j+1) (nextVisit B j l) := by
  let cur := (iterationPlanes l.cursor m d (d-j)).stop
  let c := visitChunk (visitDual B j) l.cursor cur
  obtain ⟨afterNode,endDir⟩ := visitChunk_room (visitDual B j) l.cursor cur (by (dsimp [cur,iterationPlanes]; omega))
  have h₁ : l.cursor+3 ≤ c.directory := afterNode
  have h₂ : c.directory+5*c.queries.length ≤ c.stop := endDir
  have ordered : ClosedChunk.Ordered (firstScratch fp d) (c::l.chunks) :=
    ⟨h.ordered,h.cursor,h.frontier,h₁,h₂⟩
  refine ⟨ordered,le_rfl,h.cursor.trans (by change l.cursor ≤ c.stop; omega),?_⟩
  change chunkQueries (ClosedChunk.order (c::l.chunks))=_
  rw [ClosedChunk.queries_cons,h.history,visit_calls B hj]
  rfl

theorem visitLayouts_ok {m d} (B : Mat m d) (fp : ℕ) (j : ℕ) (hj : j≤d) :
    VisitOK B fp j (visitLayouts B fp j) := by
  induction j with
  | zero =>
    refine ⟨trivial,le_rfl,le_rfl,?_⟩
    rw [Condition.emptyPrefix B 0 (Or.inl rfl),LLL.calls_nil]
    rfl
  | succ j ih => exact nextVisit_ok B (by omega) (ih (by omega))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
