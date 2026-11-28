import LinftySVP.Layered.Impl.Merge.ReportLoop
import LinftySVP.Layered.Impl.Merge.SetupPass

/-! The actual setup is the first iteration of the same loop as the reports.
Part of its one-time reservation covers the input walk before the loop. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.SetupLoop
open Algorithm Structured Kit Model Schedule LoopExit

def charge (A : Instance) := 19+NonemptyStart.bound A.a A.level
def left (A : Instance) := (rest A A.xs).length
def count (A : Instance) := (rows A A.xs).length
def model (A : Instance) := VisitLaw.scan A (rows A A.xs) (SetupPass.balance A) []
def fuel (A : Instance) := Costs.setupBound A+Costs.row A*(A.xs.length+1)+3+ReportLoop.fuel A (count A)

private theorem add_rows (r left rem bound fee start k : ℕ) (le : rem ≤ left)
    (time : k ≤ bound+r*(left-rem+1)) (bank : start+bound+r*(left+1)+40 ≤ fee) :
    k+(r*rem+20) ≤ fee-start := by
  have e := congrArg (r*·) (show left-rem+1+rem=left+1 by omega)
  rw [Nat.mul_add] at e
  omega

private theorem budget (A : Instance) {red} (call : A.callable red) (k : ℕ)
    (h : k ≤ Costs.setupBound A+Costs.row A*(A.xs.length-left A+1)) :
    k+Costs.credit A (left A) 0 ≤ Costs.setupFee A-charge A := by
  have parts := congrArg List.length (partition A A.xs); rw [List.length_append] at parts
  simp only [Costs.credit,Nat.mul_zero,Nat.add_zero]
  exact add_rows _ _ _ _ _ _ k (by (unfold left; omega)) h (Costs.setup_price A call)

private theorem iteration (s : Image) (A : Instance) {m v : Memory} (k J hold credit : ℕ) (M : Comp (AnswerAt A))
    (steps : Steps A.w (BodyText.body s) m v k) (f : SameOutside (footprint A.w) m v) (on : m 4=1)
    (room : 256 < A.w.hi) (cost : k+3+hold ≤ credit)
    (tail : Meter.Run s A (v.update ctl 1) J M hold) :
    Nonempty (Meter.Run s A m (k+3+J) M credit) := by
  let mid (z : Memory) := z=v
  let p := Prime.Execution.deterministic steps (fun _ => ()) mid rfl () rfl
  let head : Prime.Execution A.w (BodyText.body s) m k (Comp.pure ()).value (fun _ => ()) mid :=
    {p with distribution := fun st hs => (p.distribution st hs).trans (Comp.value_pure ()).symm}
  have next (z : Memory) (hz : mid z) : Meter.Run s A (z.update ctl 1) J M hold := (show z=v from hz) ▸ tail
  have joined := Meter.one (m:=m) (K:=k) (J:=J) s A 0 (Comp.pure ()) (fun _ => M) (fun _ => ()) mid credit
    (fun _ => hold) on room head (fun z (hz : z=v) => hz ▸ f) next
    (fun x _ => ⟨0,by cases x; simp [Comp.pure],le_rfl⟩) (fun _ _ _ => by simpa only [Nat.add_zero] using cost)
  exact ⟨joined.some.relabel (Comp.pure_bind ..)⟩

theorem run (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) {m} (init : NonemptyStart.Output A.a A.w A.d A.level A.xs A.ys m) :
    Nonempty (Meter.Run s A m (fuel A) (model A) (Costs.setupFee A-charge A)) := by
  let c := count A
  let t := left A
  let cash := SetupPass.balance A
  let hold := Costs.credit A t 0
  obtain ⟨v,k,steps,kc,f,result⟩ := SetupPass.steps s ad guard A call sz m init
  have future : Cursor.Future A (rows A A.xs) t [] cash v := result
  have next := ReportLoop.future s A c (ReportLoop.active s ad guard A call sz c) (Cursor.future_control future) le_rfl
  have credit := budget A call (k+3) kc
  have cost : k+3 ≤ Costs.setupBound A+Costs.row A*(A.xs.length+1) :=
    kc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have joined := iteration s A k (ReportLoop.fuel A c) hold (Costs.setupFee A-charge A) (model A)
    steps f init.live (by (have := A.w.above; have := init.packet.room; omega)) credit next.some
  exact ⟨joined.some.weaken (by (unfold fuel; dsimp only [c]; omega))⟩

end LinftySVP.Layered.Main.Impl.Merge.SetupLoop
