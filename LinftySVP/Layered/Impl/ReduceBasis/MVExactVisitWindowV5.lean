import LinftySVP.Layered.Impl.ReduceBasis.MVExactPaidVisitsV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code)
open private visit_start visit_guard visit_reset nodes_above from
  LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFoldV4

def WindowRun (w : Window) (t : Text) (P Q : Memory → Prop) :=
  ∀ u, P u → ∃ v k, Steps w t u v k ∧ Q v

theorem WindowRun.seq {w a b P Q S} (f : WindowRun w a P Q) (g : WindowRun w b Q S) :
    WindowRun w (.seq a b) P S := by
  intro u pre
  obtain ⟨v,i,x,post⟩ := f u pre
  obtain ⟨z,j,y,last⟩ := g v post
  exact ⟨z,i+j,x.seq y,last⟩

theorem windowRun_of_public {w t D P Q n} (f : Top.PFrag w t D P Q n) : WindowRun w t P Q := by
  intro u h
  obtain ⟨v,j,st,_,_,endState⟩ := f u h
  exact ⟨v,j,st,endState⟩

/-- The actual guard and back edge are checked in this very window for every
visited rank. The guard read on termination is included even when count is zero. -/
theorem visit_loop_in {m d} (w : Window) (p : ℕ) (B : Mat m d) (count : ℕ) (hp : 257 < p)
    (registers : ctl < w.hi) (wide : (min d count).size ≤ (w.env 0).width)
    (each : ∀ j < min d count, WindowRun w visitText (iterationInput p B count j) (iterationInput p B count (j+1))) :
    WindowRun w (.whilePos 234 visitText) (iterationInput p B count 0) (iterationInput p B count (min d count)) := by
  let N := min d count
  let P := iterationInput p B count
  let fp := p+2*m*d
  have reset (j : ℕ) (hj : j≤N) {u : Memory} (h : P j u) : P j (u.update ctl 1) := by
    have ok := visitLayouts_ok B fp j (hj.trans (Nat.min_le_left ..))
    exact visit_reset B p fp count j _ hp (by (dsimp [fp]; omega)) (nodes_above (by change 257<fp+96+2*(d*d); omega) ok.ordered) h
  have go (n j : ℕ) (total : j+n=N) : WindowRun w (.whilePos 234 visitText) (P j) (P N) := by
    induction n generalizing j with
    | zero =>
      obtain rfl : j=N := by omega
      intro u h
      have z : u 234=(0:ℤ) := by simpa [N] using visit_guard B p fp count N _ h
      exact ⟨_,3,Steps.whileDone (r := (234:R)) (by change ¬0 < u 234; rw [z]; decide) registers
        (by change bits (u 234) ≤ _; rw [z]; exact Nat.zero_le _),reset N le_rfl h⟩
    | succ n ih =>
      intro u h
      have key := visit_guard B p fp count j _ h
      change u 234=((N-j:ℕ):ℤ) at key
      obtain ⟨v,i,st,next⟩ := each j (by omega) u h
      obtain ⟨z,k,rest,out⟩ := ih (j+1) (by omega) (v.update ctl 1) (reset _ (by omega) next)
      exact ⟨z,_,Steps.whileMore (r := (234:R)) (key ▸ by omega) registers
        (key ▸ Kern.bits_nat ((Nat.size_le_size (Nat.sub_le N j)).trans wide)) st rest,out⟩
  exact go N 0 (by omega)

theorem visit_prefix_in {m d} (w : Window) (p : ℕ) (B : Mat m d) (count top : ℕ)
    (hp : 257 < p) (registers : ctl < w.hi) (wide : (min d count).size ≤ (w.env 0).width)
    (start : WindowRun w (code prefixStart)
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count))) (Known (loopEntry B p (p+2*m*d) count)))
    (each : ∀ j < min d count, WindowRun w visitText (iterationInput p B count j) (iterationInput p B count (j+1)))
    (flat : WindowRun w (code ConditionProgram.flatten) (iterationInput p B count (min d count))
      (prefixOutput p B count (visitExit p B count top))) :
    WindowRun w (code (ConditionProgram.prefixCode Mapped.basicCode))
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count)))
      (prefixOutput p B count (visitExit p B count top)) := by
  intro u h
  obtain ⟨v,i,first,init⟩ := start u h
  obtain ⟨z,j,middle,doneState⟩ := visit_loop_in w p B count hp registers wide each v (visit_start B p _ count init)
  obtain ⟨x,k,last,out⟩ := flat z doneState
  let head := ([ConditionProgram.startFrame,SlideMatrices.lll 0 1 2 10]++countParts).map code
  exact ⟨x,_,SlideLink.steps head _ (first.seq (middle.seq (last.seq (Steps.skip w x)))),out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
