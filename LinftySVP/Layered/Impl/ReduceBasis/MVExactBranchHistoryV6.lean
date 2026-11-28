import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallVisitV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

def pendingChunk (fp node : ℕ) (cs : List ClosedChunk) (u : Memory) :=
  u (fp+59)=(node:ℤ) ∧ u (fp+58)=((chunkQueries (ClosedChunk.order cs)).length:ℤ) ∧
    u node=0 ∧ ClosedChunk.Stored node cs u

def branchReport (fp : ℕ) (c : ClosedChunk) (v : Memory) :=
  Known [reg 14 fp,field fp 75 c.queries.length,field fp 76 c.directory] v ∧
    DurableDir (c.node+3) c.stop c.directory c.queries v

def committedChunk (fp : ℕ) (c : ClosedChunk) (cs : List ClosedChunk) (v : Memory) :=
  ClosedChunk.Stored 0 (c::cs) v ∧ v (fp+58)=((chunkQueries (ClosedChunk.order (c::cs))).length:ℤ)

theorem small_report {m r} (D : Mat m r) (fp node rp old pk : ℕ) (small : r<4) (hn : 257<node)
    (room : node+3 ≤ rp) {v} (out : smallVisitResult D fp rp old pk v) : branchReport fp (visitChunk D node rp) v := by
  have count : (childRun D).calls.length=1 := by simp [childRun,small,query]
  have dir : (visitChunk D node rp).directory=rp := by simp [visitChunk,small]
  refine ⟨?_,small_chunk_return D node rp small hn room out.2⟩
  change Known [reg 14 fp,field fp 75 (childRun D).calls.length,field fp 76 (visitChunk D node rp).directory] v
  rw [count,dir]
  apply known_of_subset _ out.1
  intro s h
  simp at h
  rcases h with rfl|rfl|rfl <;> simp [smallDoneWords,initialControls]

theorem long_report {m r} (D : Mat m r) (fp node rp old pk : ℕ) (saved : Fin 7 → ℤ) (frame : saved 0=(fp:ℤ))
    (large : 4≤r) (room : node+3 ≤ rp) {v} (out : longResult D fp rp old pk saved v) :
    branchReport fp (visitChunk D node rp) v := by
  obtain ⟨h,dir⟩ := long_chunk_return D fp node rp old pk saved large room out
  exact ⟨⟨(scalar_holds ..).mpr ((out.1 0).trans frame),h.1,h.2.1,trivial⟩,dir⟩

def smallBranchArea (fp rp m r : ℕ) := smallHeadChanges fp rp m r ∪ smallRestChanges fp rp r
def longBranchArea {m r} (D : Mat m r) (fp rp : ℕ) :=
  longOpeningWrites fp rp m r ∪ afterShortWrites fp (rp+7) (shortBudget (rp+7) D).top

theorem small_history_frame (fp floor node rp m r : ℕ) (hf : 257<fp) (base : fp+96 ≤ floor)
    (low : floor≤node) (free : node+3 ≤ rp) (i : ℕ)
    (atOld : i=fp+59 ∨ i=fp+58 ∨ (floor ≤ i ∧ i ≤ node)) : i∉smallBranchArea fp rp m r := by
  have heap := Mapped.basic_heap (p := askWork rp m r) (m := m) (d := r)
  have afterNode : rp<askWork rp m r := by unfold askWork; omega
  simp only [smallBranchArea,smallHeadChanges,entryChanges,smallSetupWrites,askPreparedWrites,MVTrace.Area.cells,
    smallRestChanges,queryAfterWrites,smallCopyWrites,SlideQuery.setupCells,MV.cursors,SlideQuery.copyWrites,
    numericalBank,smallCommitChanges,commitWrites,SlideQuery.recordCells,Face.bankArea,show ctl=256 from rfl,
    Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
  omega

theorem long_history_frame {m r} (D : Mat m r) (fp floor node rp : ℕ) (hf : 257<fp) (base : fp+96 ≤ floor)
    (low : floor≤node) (free : node+3 ≤ rp) (i : ℕ)
    (atOld : i=fp+59 ∨ i=fp+58 ∨ (floor ≤ i ∧ i ≤ node)) : i∉longBranchArea D fp rp := by
  simp only [longBranchArea,longOpeningWrites,volumeWrites,layoutWrites,prepareWrites,afterShortWrites,
    receiveHeadWrites,restoreWrites,receiveWrites,numericalBank,Face.bankArea,show ctl=256 from rfl,
    Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
