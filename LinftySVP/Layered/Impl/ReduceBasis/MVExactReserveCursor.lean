import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveSpace
import LinftySVP.Layered.Impl.ReduceBasis.MVExactLargeVisitV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

def visitNode {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  (visitLayouts B (p+2*m*d) j).cursor

def visitWork {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  (iterationPlanes (visitNode p B j) m d (d-j)).stop

theorem visit_work_fresh {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :
    visitNode p B j + 3 ≤ visitWork p B j := by dsimp only [visitWork,iterationPlanes]; omega

theorem visit_work_high {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j≤d) :
    257 < visitWork p B j := by
  have h : p+2*m*d+96+2*(d*d) ≤ visitNode p B j := (visitLayouts_ok B (p+2*m*d) j hj).cursor
  have f := visit_work_fresh p B j
  omega

theorem reserve_slice_seven (m d W : ℕ) : 7 ≤ reserveSlice m d W := by
  have pos : 1 ≤ (m+d+2)^4 := Nat.one_le_pow _ _ (by omega)
  have h := reserve_local_cells m d W
  omega

/-- The large visit retains its canonical scratch cursor, and releases the
rest of the short child's workspace on return. The small visit retains the
five-word descriptor, coefficient and rational basis packet. -/
theorem reserve_chunk_stop {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    let cur := visitWork p B j
    let c := visitChunk (visitDual B j) (visitNode p B j) cur
    c.stop ≤ cur + 2*reserveSlice m d (width B) := by
  intro cur c
  let D := visitDual B j
  let s := reserveSlice m d (width B)
  by_cases small : d-j<4
  · change (if d-j<4 then askWork cur m (d-j) else _) ≤ _
    rw [ite_eq_left small]
    have a := reserve_ask cur m d (d-j) (width B) (Nat.sub_le ..)
    omega
  · change (if d-j<4 then _ else SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia) ≤ _
    rw [ite_eq_right small]
    have high : 257<cur+7 := by have := visit_work_high p B hp hj.le; dsimp only [cur]; omega
    let l := SlideShort.canonical (@basicMV) (Mapped.shortArgs D) (cur+7) high
    have hold : l.up ≤ l.work := by dsimp only [SlideShort.Layout.work,SlideShort.Layout.hp,SlideShort.Layout.cp]; omega
    have localRoom := short_layout_room D (cur+7) high (visit_admissible B ad hj)
    change l.work+_+_+_ ≤ cur+7+shortCells m (d-j) (width D) at localRoom
    have cells : shortCells m (d-j) (width D) ≤ s := reserve_short_cells B ad j
    change l.up ≤ cur+2*s
    omega

private theorem cursor_step {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    visitNode p B (j+1) + 5*(childRun (visitDual B j)).calls.length ≤
      visitNode p B j + 6*reserveSlice m d (width B) := by
  let cur := visitWork p B j
  let node := visitNode p B j
  let c := visitChunk (visitDual B j) node cur
  let s := reserveSlice m d (width B)
  have a : cur ≤ node+s := reserve_planes node m d (d-j) (width B) (Nat.sub_le ..)
  have b : c.stop ≤ cur+2*s := reserve_chunk_stop p B ad hp hj
  obtain ⟨start,finish⟩ := visitChunk_room (visitDual B j) node cur (visit_work_fresh p B j)
  change node+3 ≤ c.directory at start
  change c.directory+5*(childRun (visitDual B j)).calls.length ≤ c.stop at finish
  change c.stop+5*(childRun (visitDual B j)).calls.length ≤ node+6*s
  omega

/-- The old cursor and one more copy of every descriptor are bounded
together. Repeated queries are counted at each occurrence in the log. -/
theorem reserve_frontier {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) (j : ℕ) (hj : j≤d) :
    visitNode p B j + 5*(conditionPrefix B j).calls.length ≤
      p+(6*j+1)*reserveSlice m d (width B) := by
  induction j with
  | zero =>
    rw [Condition.emptyPrefix B 0 (Or.inl rfl),LLL.calls_nil]
    simpa only [visitNode,visitLayouts,firstVisit,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      reserve_start p m d (width B)
  | succ j ih =>
    have h : j<d := by omega
    have step := cursor_step p B ad hp h
    rw [visit_calls B h,List.length_append]
    have split : (6*(j+1)+1)*reserveSlice m d (width B) =
        (6*j+1)*reserveSlice m d (width B)+6*reserveSlice m d (width B) := by
      rw [show 6*(j+1)+1=(6*j+1)+6 by omega,Nat.add_mul]
    rw [split]
    omega

theorem reserve_frontier_room {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j≤d) :
    visitNode p B j + 5*(conditionPrefix B j).calls.length + 10*reserveSlice m d (width B) ≤
      reserveTop p B := by
  let s := reserveSlice m d (width B)
  have past := reserve_frontier p B ad hp j hj
  have total := reserve_slice_total m d (width B)
  have count : (6*j+1+10)*s ≤ (16*(d+2))*s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at count
  change _ ≤ p+reserveCells m d (width B)
  dsimp only [s] at count
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
