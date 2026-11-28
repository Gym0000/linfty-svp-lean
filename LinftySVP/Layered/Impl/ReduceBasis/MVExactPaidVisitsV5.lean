import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitHistoryV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code)
open private visit_start visit_guard visit_reset nodes_above fold_exit saturate_count from
  LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFoldV4

def loopCharge (fee : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 => 3+fee j+loopCharge fee (j+1) n

theorem loopCharge_eq (fee : ℕ → ℕ) (j n : ℕ) :
    loopCharge fee j n = 3*(n+1)+∑ i ∈ Finset.range n, fee (j+i) := by
  induction n generalizing j with
  | zero => simp [loopCharge]
  | succ n ih =>
    rw [loopCharge,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have shift : (fun i : ℕ => fee (j+(i+1))) = (fun i => fee (j+1+i)) := by
      funext i; exact congrArg fee (by omega)
    rw [shift]
    omega

theorem visits_length {m d} (B : Mat m d) (fp j : ℕ) :
    (visitLayouts B fp j).chunks.length=j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

def visitExit {m d} (p : ℕ) (B : Mat m d) (count top : ℕ) : PrefixLayout :=
  let fp := p+2*m*d
  let dir := (visitLayouts B fp (min d count)).cursor
  ⟨dir,dir+5*(conditionPrefix B count).calls.length,top⟩

def prefixOutput {m d} (p : ℕ) (B : Mat m d) (count : ℕ) (l : PrefixLayout) (u : Memory) :=
  let fp := p+2*m*d
  let s := conditionPrefix B count
  Known (frontInputs B s fp p (fp+96) l.directory l.cursor) u ∧ DurableDir (fp+96) l.cursor l.directory s.calls u

def startCharge {m d} (B : Mat m d) := 104+((lll B).work+SlideLLL.wrapperFee m d+22)

def flatCharge {m d} (B : Mat m d) (count : ℕ) := 30+61*(min d count)+50*(conditionPrefix B count).calls.length

theorem visit_exit_paid {m d} (p : ℕ) (B : Mat m d) (count top : ℕ) (hp : 257 < p) :
    let fp := p+2*m*d
    let v := visitLayouts B fp (min d count)
    let l := visitExit p B count top
    Paid (code ConditionProgram.flatten) (flatWrites fp v.cursor l.cursor)
      (VisitAt B p fp count (min d count) v) (prefixOutput p B count l) (flatCharge B count) := by
  intro fp v l
  have ok := visitLayouts_ok B fp (min d count) (Nat.min_le_left ..)
  let xs := ClosedChunk.order v.chunks
  let floor := firstScratch fp d
  have input (u : Memory) (pre : VisitAt B p fp count (min d count) v u) :
      Known (flatInputs fp (firstNode xs) v.cursor) u ∧ Chain floor v.cursor xs u := by
    refine ⟨?_,ClosedChunk.as_chain ok.ordered pre.2 ok.frontier⟩
    apply known_of_subset _ pre.1
    intro x hit
    simp [flatInputs] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> simp [visitFields,initialControls,xs]
  have cnt : xs.length=min d count := by simpa [xs,ClosedChunk.order,v] using visits_length B fp (min d count)
  have hist : chunkQueries xs=(conditionPrefix B count).calls := ok.history.trans (congrArg Run.calls (saturate_count B count))
  have counted := flatten_uniform fp floor v.cursor xs (by (dsimp [fp]; omega)) (by dsimp [floor,firstScratch]; omega)
    ok.cursor (ClosedChunk.rooms ok.ordered ok.frontier)
  rw [flatten_allowance,cnt,hist] at counted
  have finish := fold_exit B p fp count v hp (by (dsimp [fp]; ring)) ok
  apply (SlideBudget.paid_iff finish _).mpr
  apply (SlideBudget.actual_le_iff finish _).mpr
  intro u pre w v' k st
  obtain ⟨b,run⟩ := counted
  obtain ⟨_,_,st',fund,_,_⟩ := run b.window b.fits_window u (input u pre)
  exact (unique_steps st st').le.trans fund

def iterationInput {m d} (p : ℕ) (B : Mat m d) (count j : ℕ) : Memory → Prop :=
  let fp := p+2*m*d
  VisitAt B p fp count j (visitLayouts B fp j)

def visitText := code (ConditionProgram.iteration Mapped.basicCode)

def paidVisit {m d} (p : ℕ) (B : Mat m d) (count top j fee : ℕ) :=
  Paid visitText (prefixArea (p+2*m*d) (visitExit p B count top)).cells
    (iterationInput p B count j) (iterationInput p B count (j+1)) fee

theorem paid_visit_loop {m d} (p : ℕ) (B : Mat m d) (count top : ℕ) (fee : ℕ → ℕ) (hp : 257 < p)
    (each : ∀ j < min d count, paidVisit p B count top j (fee j)) :
    let N := min d count
    let E := (prefixArea (p+2*m*d) (visitExit p B count top)).cells
    Paid (.whilePos 234 visitText) E (iterationInput p B count 0) (iterationInput p B count N)
      (loopCharge fee 0 N) := by
  intro N E
  let fp := p+2*m*d
  let P := iterationInput p B count
  have hc : ctl∈E := Finset.mem_union_left _ (by decide)
  have reset (j : ℕ) (hj : j≤N) (u : Memory) (h : P j u) : P j (u.update ctl 1) := by
    exact visit_reset B p fp count j _ hp (by (dsimp [fp]; omega))
      (nodes_above (by change 257 < fp+96+2*(d*d); omega) (visitLayouts_ok B fp j (hj.trans (Nat.min_le_left ..))).ordered) h
  have go (n j : ℕ) (total : j+n=N) : Paid (.whilePos 234 visitText) E (P j) (P N) (loopCharge fee j n) := by
    induction n generalizing j with
    | zero =>
      obtain rfl : j=N := by omega
      exact Paid.done (x := (0:ℤ)) (by decide)
        (fun u h => by simpa [N] using visit_guard B p fp count (min d count) _ h) hc (reset _ le_rfl)
    | succ n ih =>
      have h : j<N := by omega
      exact Paid.more (x := ((N-j:ℕ):ℤ)) (by omega) (fun _ h => visit_guard B p fp count j _ h)
        hc (reset (j+1) (by omega)) (each j h) (ih (j+1) (by omega))
  exact go N 0 (by omega)

theorem visit_prefix_paid {m d} (p : ℕ) (B : Mat m d) (count top : ℕ) (fee : ℕ → ℕ)
    (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    (boot : (startupArea (p+2*m*d) m d).hi ≤ top) (exitRoom : (visitExit p B count top).cursor ≤ top)
    (each : ∀ j < min d count, paidVisit p B count top j (fee j)) :
    let l := visitExit p B count top
    Paid (code (ConditionProgram.prefixCode Mapped.basicCode)) (prefixArea (p+2*m*d) l).cells
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count)))
      (prefixOutput p B count l) (startCharge B + (loopCharge fee 0 (min d count)+(flatCharge B count+0))) := by
  intro l
  let fp := p+2*m*d
  let E := (prefixArea fp l).cells
  let v := visitLayouts B fp (min d count)
  have cur : fp+96+2*(d*d) ≤ v.cursor := (visitLayouts_ok B fp (min d count) (Nat.min_le_left ..)).cursor
  change v.cursor+5*(conditionPrefix B count).calls.length ≤ top at exitRoom
  have first := SlideInstall.keepPaid (prefix_start_uniform p B count hp ad) (E := E)
    (Finset.union_subset_union (fun _ => id) (Finset.Ico_subset_Ico le_rfl boot)) (fun _ h => h)
    (fun _ u _ _ h => show iterationInput p B count 0 u from visit_start B p fp count h)
  have sub : flatWrites fp v.cursor l.cursor ⊆ E := by
    intro i h
    change i∈Face.bankArea ∪ Finset.Ico fp top
    change i∈flatWrites fp v.cursor (v.cursor+5*(conditionPrefix B count).calls.length) at h
    simp [flatWrites,flatOpenWrites,walkWrites,itemHeadWrites,SlideCount.scratch,SlideCopy.ctr,
      Port.reg,Face.bankArea,show ctl=256 from rfl] at h ⊢
    omega
  have finish := SlideInstall.keepPaid (visit_exit_paid p B count top hp) sub (fun _ h => h) (fun _ _ _ _ h => h)
  have rest := (paid_visit_loop p B count top fee hp each).seq
    (finish.seq (SlideStraightCost.paid (SlideSwitch.skip E (prefixOutput p B count l)) rfl))
  exact SlideLink.paid (([ConditionProgram.startFrame,SlideMatrices.lll 0 1 2 10]++countParts).map code) _ first rest

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
