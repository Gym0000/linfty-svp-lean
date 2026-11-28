import LinftySVP.Layered.Impl.Merge.Meter

/-! Well-founded iteration over occurrence positions of the frozen scan.
The original left-row and retained-vector credits are spent on the corresponding real paths. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ReportLoop
open Algorithm Structured Kit Model Schedule LoopExit VisitState
open scoped Classical

def ceiling (A : Instance) := Costs.body A+Costs.row A*(A.xs.length+1)
def fuel (A : Instance) (n : ℕ) := n*(ceiling A+3)+3
def credit {A : Instance} (c : Schedule.Cursor A) (acc : List (Vec A.n)) : Answer Bool → ℕ
  | .error _ => Costs.emit A*acc.length+23
  | .ok b => Costs.credit A (Cursor.leftAfter c) (VisitLaw.nextAcc c acc b).length

private theorem allocate (r e len old new body fee held : ℕ) (le : new ≤ old) (price : body+e+20 ≤ fee)
    (next : held ≤ r*new+e*(len+1)+23) :
    body+r*(old-new)+3+held ≤ r*old+e*len+20+fee := by
  have sum := congrArg (r*·) (Nat.sub_add_cancel le)
  rw [Nat.mul_add] at sum
  rw [Nat.mul_succ] at next
  omega

theorem pays (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (out : Answer Bool) (rate : Meter.rate A) :
    ReportBody.charge A c+3+credit c acc out ≤ Costs.credit A (c.tail.length+1) acc.length+Costs.fee A := by
  apply allocate _ _ _ _ _ _ _ _ (Cursor.leftAfter_le c) rate
  cases out with
  | error _ => simp only [credit,Nat.mul_succ]; omega
  | ok b => cases b <;> simp only [credit,VisitLaw.nextAcc,Costs.credit,ite_true,Bool.false_eq_true,ite_false,List.length_cons,Nat.mul_succ] <;> omega

private theorem fuel_step (A : Instance) (c : Schedule.Cursor A) (j : ℕ) :
    ReportBody.charge A c+3+fuel A j ≤ fuel A (j+1) := by
  have short : c.tail.length+1 ≤ A.xs.length := by rw [c.split]; simp
  have le := Nat.mul_le_mul_left (Costs.row A) (show c.tail.length+1-Cursor.leftAfter c ≤ A.xs.length+1 by omega)
  unfold ReportBody.charge fuel ceiling
  rw [Nat.succ_mul]; omega

private theorem done (s : Image) (A : Instance) {acc m} (h : Cursor.Closed A acc none m) (left cash j : ℕ) :
    Nonempty (Meter.Run s A m (fuel A j) (VisitLaw.scan A [] cash acc) (Costs.credit A left acc.length)) := by
  let answer := Cursor.answer none acc
  have p := Meter.stop s A h (costed 3 answer) 3 (Costs.credit A left acc.length) (costed_value ..)
    (by simp [costed,answer]) (by unfold Costs.credit; omega)
  exact ⟨p.some.weaken (by unfold fuel; omega : 3 ≤ fuel A j)⟩

private theorem stopped (s : Image) (A : Instance) {acc m} (e : Stop) (h : Cursor.Closed A acc (some e) m) (j : ℕ) :
    Nonempty (Meter.Run s A m (fuel A j) (Comp.pure (.error e)) (Costs.emit A*acc.length+23)) := by
  have p := Meter.stop s A h (Comp.pure (.error e)) 0 (Costs.emit A*acc.length+23) (Comp.value_pure _) (by simp [Comp.pure,Cursor.answer]) (by omega)
  exact ⟨p.some.weaken (by unfold fuel; omega : 3 ≤ fuel A j)⟩

abbrev Active (s : Image) (A : Instance) (j : ℕ) := ∀ (c : Schedule.Cursor A) (acc : List (Vec A.n)) (cash : ℕ)
    (m : Memory), Cursor.Ready A c acc cash m → c.suffix.length ≤ j →
    Nonempty (Meter.Run s A m (fuel A j) (VisitLaw.scan A c.suffix cash acc) (Costs.credit A (c.tail.length+1) acc.length))

theorem future (s : Image) (A : Instance) (j : ℕ) (ind : Active s A j) {ps left acc cash m}
    (h : Cursor.Future A ps left acc cash m) (len : ps.length ≤ j) :
    Nonempty (Meter.Run s A m (fuel A j) (VisitLaw.scan A ps cash acc) (Costs.credit A left acc.length)) := by
  rcases h with ⟨endRow,rfl⟩|⟨d,ready,rfl,rfl⟩
  · exact done s A endRow left cash j
  · exact ind d acc cash m ready len

private theorem resume_step (s : Image) (A : Instance) (j : ℕ) (ind : Active s A j) (c : Schedule.Cursor A)
    (acc : List (Vec A.n)) (money : ℕ) (m v : Memory) (len : c.pending.length ≤ j)
    (h : ReportBody.post A c acc money m v) :
    Nonempty (Meter.Run s A (v.update ctl 1) (fuel A j) (VisitLaw.continuation A c money acc (decode acc.length v))
      (credit c acc (decode acc.length v))) := by
  obtain ⟨_,hit⟩ := h
  cases eq : decode acc.length v with
  | error e =>
    rw [eq] at hit
    exact stopped s A e (Cursor.closed_control hit) j
  | ok b =>
    rw [eq] at hit
    exact future s A j ind (Cursor.future_control hit) len

theorem active (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance) {red}
    (call : A.callable red) (sz : A.size) (j : ℕ) : Active s A j := by
  induction j with
  | zero =>
    intro c acc money m h len
    rw [c.expose,List.length_cons] at len; omega
  | succ j ih =>
    intro c acc money m h len
    have tail : c.pending.length ≤ j := by rw [c.expose,List.length_cons] at len; omega
    have above := A.w.above
    have room : 256 < A.w.hi := by have := h.carry.live.packet.room; omega
    let decision := VisitLaw.decision A c acc.length money
    let actual := (ReportBody.execute s ad guard A call sz c h).some
    let after (v : Memory) (hv : ReportBody.post A c acc money m v) :=
      (resume_step s A j ih c acc money m v tail hv).some
    have joined := Meter.one (m:=m) (K:=ReportBody.charge A c) (J:=fuel A j) s A (Costs.fee A) (VisitLaw.decision A c acc.length money) (VisitLaw.continuation A c money acc) (decode acc.length) (ReportBody.post A c acc money m)
      (Costs.credit A (c.tail.length+1) acc.length) (credit c acc) h.active room actual
      (fun _ hx => hx.1) after (VisitLaw.fee_witness A c acc.length money) (fun rate v _ => pays A c acc (decode acc.length v) rate)
    exact ⟨(joined.some.weaken (fuel_step A c j)).relabel (VisitLaw.unroll A c money acc).symm⟩

end LinftySVP.Layered.Main.Impl.Merge.ReportLoop
