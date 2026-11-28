import LinftySVP.Layered.Impl.Merge.ReportBody
import LinftySVP.Layered.Impl.Merge.LoopExit
import LinftySVP.Layered.Impl.Merge.WhileStep

/-! Per-output model costs and retained-buffer credit for the very same
Returning whose placed prefixes are bounded. The fuel ceiling is independent of pricing. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Meter
open Algorithm Structured Kit Model Schedule LoopExit
open Machine (Reg)
open private Prime.Execution.endState from LinftySVP.Layered.Impl.Prime.Execution
open scoped Classical

def rate (A : Instance) := Costs.body A+Costs.emit A+20 ≤ Costs.fee A
def result (A : Instance) (m z : Memory) := SameOutside (footprint A.w) m z ∧ closed A z
structure Run (s : Image) (A : Instance) (m : Memory) (K : ℕ) (model : Comp (AnswerAt A)) (credit : ℕ) where
  path : Prime.Execution A.w (BodyText.loop s) m K model.value (decoded A) (result A m)
  paid : rate A → ∀ L st, st.mem=m → st.halted=false → st.pc+(lowered (BodyText.loop s)).size ≤ L →
    ∀ z ∈ (path.exec.law st).support, ∃ k, (decoded A z.2.mem,k) ∈ model.dist.support ∧
      z.2.time+A.w.unit L*owed A z.2.mem ≤ st.time+A.w.unit L*(credit+k)

def Run.weaken {s A m k model credit} (p : Run s A m k model credit) {j} (bound : k ≤ j) : Run s A m j model credit :=
  ⟨p.path.weaken bound (fun _ h => h),p.paid⟩

def Run.relabel {s A m k model credit} (p : Run s A m k model credit) {other} (same : model=other) : Run s A m k other credit :=
  same ▸ p

private theorem budget (start t last u a b c k : ℕ) (first : t ≤ start+u*a)
    (second : last ≤ t+u*b) (bound : a+b ≤ c+k) : last ≤ start+u*(c+k) := by
  calc
    last ≤ (start+u*a)+u*b := second.trans (Nat.add_le_add_right first _)
    _ = start+u*(a+b) := by rw [Nat.mul_add,Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left u bound) _

theorem stop (s : Image) (A : Instance) {acc stop m} (endRow : Cursor.Closed A acc stop m)
    (model : Comp (AnswerAt A)) (fee credit : ℕ) (value : model.value=PMF.pure (Cursor.answer stop acc))
    (entry : (Cursor.answer stop acc,fee) ∈ model.dist.support)
    (cost : 3+(Costs.emit A*acc.length+20) ≤ credit+fee) : Nonempty (Run s A m 3 model credit) := by
  obtain ⟨v,steps,f,h⟩ := LoopExit.execute s A endRow
  have read := decoded_eq h
  let p := Prime.Execution.deterministic steps (decoded A) (result A m) ⟨f,_,_,h⟩ _ read
  let run : Prime.Execution A.w (BodyText.loop s) m 3 model.value (decoded A) (result A m) :=
    {p with distribution := fun st hs => (p.distribution st hs).trans value.symm}
  refine ⟨⟨run,?_⟩⟩
  intro _ L st hs live lim z hz
  have eq := (PMF.mem_support_pure_iff ..).mp hz
  have mem : z.2.mem=v := by rw [eq]; simpa only [Prime.Execution.endState,dite_eq_left hs] using (steps st hs).choose_spec.1
  have charge := p.time L st hs live lim z hz
  have owes : owed A z.2.mem=Costs.emit A*acc.length+20 := mem ▸ owed_at h
  exact ⟨fee,(mem ▸ read).symm ▸ entry,by rw [owes]; exact budget st.time z.2.time _ _ 3 _ credit fee charge le_rfl cost⟩

theorem one {α : Type} (s : Image) (A : Instance) {m K J} (fee : ℕ) (step : Comp α) (rest : α → Comp (AnswerAt A))
    (read : Memory → α) (mid : Memory → Prop) (cash : ℕ) (carry : α → ℕ)
    (active : m 4=1) (room : 256 < A.w.hi) (front : Prime.Execution A.w (BodyText.body s) m K step.value read mid)
    (after : ∀ v, mid v → SameOutside (footprint A.w) m v)
    (again : ∀ v, mid v → Run s A (v.update ctl 1) J (rest (read v)) (carry (read v)))
    (witness : ∀ x ∈ step.value.support, ∃ k, (x,k) ∈ step.dist.support ∧ fee ≤ k)
    (enough : rate A → ∀ v, mid v → K+3+carry (read v) ≤ cash+fee) :
    Nonempty (Run s A m (K+3+J) (step.bind rest) cash) := by
  let D : WhileStep.Iteration α (AnswerAt A) A.w (4:Reg) (BodyText.body s) m K J := {
    read := read, mid := mid, model := step.value, rest := fun x => (rest x).value, decode := decoded A, post := result A m,
    on := by change 0 < m 4; omega
    room := room
    word := active ▸ Rank.address_word A.w (by omega : 1 ≤ A.w.hi)
    front := front
    next := fun v h => (again v h).path.weaken le_rfl (fun _ hv =>
      ⟨((after v h).update (by simp [footprint,show ctl=256 from rfl]) 1).trans hv.1,hv.2⟩) }
  let p := D.execution
  let exec : Prime.Execution A.w (BodyText.loop s) m (K+3+J) (step.bind rest).value (decoded A) (result A m) :=
    {p with distribution := fun st hs => (p.distribution st hs).trans (Comp.value_bind step rest).symm}
  refine ⟨⟨exec,?_⟩⟩
  intro price L st hs on limit z hz
  obtain ⟨x,hx,h,y,hy,rfl⟩ := D.members hs hz
  let t := Returning.loopTest (WhileStep.Iteration.addr (4:Reg)) st
  let u := Returning.loopReturn ctl st x.2
  have sup : read x.2.mem ∈ step.value.support := (front.distribution t hs) ▸ (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  obtain ⟨i,ci,lo⟩ := witness _ sup
  obtain ⟨j,cj,cost⟩ := (again _ h).paid price L u rfl rfl (by simpa only [u,Returning.loopReturn_pc] using limit) y hy
  have time := D.to_back st hs on limit x hx
  have available := enough price x.2.mem h
  refine ⟨i+j,VisitLaw.lift_cost step rest ci cj,?_⟩
  exact budget st.time u.time _ _ (K+3) (carry (read x.2.mem)+j) cash (i+j) time cost (by omega)

end LinftySVP.Layered.Main.Impl.Merge.Meter
