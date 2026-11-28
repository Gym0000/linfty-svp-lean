import LinftySVP.Layered.Impl.Merge.Schedule
import LinftySVP.Layered.Impl.Merge.ReportTest
import LinftySVP.Layered.Impl.Merge.Costs

/-! A logical step checks work before the current right ID, and checks the
list cap only after an eligible true draw. The continuation retains the same
left occurrence and rank order as the physical cursor. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.VisitLaw
open Algorithm Model Schedule
open scoped Classical

def limit (n len : ℕ) : Answer Bool → Answer Bool
  | .error e => .error e
  | .ok false => .ok false
  | .ok true => if len < Lcap n then .ok true else .error .list

def test (A : Instance) (c : Schedule.Cursor A) (len : ℕ) : Comp (Answer Bool) :=
  if eligible A.R.value A.r.value c.x c.y then
    andThen (bernoulli (q A.n) (attempts A.n A.a.S)) (fun b => Comp.pure (limit A.n len (.ok b)))
  else Comp.pure (.ok false)

def charged {α : Type} (price money : ℕ) (c : Comp α) (bad : α) :=
  if price ≤ money then Comp.pay price c else costed (price+3) bad

def decision (A : Instance) (c : Schedule.Cursor A) (len money : ℕ) : Comp (Answer Bool) :=
  charged (Costs.fee A) money (test A c len) (.error .work)

def nextAcc {A : Instance} (c : Schedule.Cursor A) (acc : List (Vec A.n)) (kept : Bool) :=
  if kept then (c.x-c.y)::acc else acc

def scan (A : Instance) (ps : List (Pair A)) (left : ℕ) (acc : List (Vec A.n)) :=
  Model.mergeScan A.a.S A.R.value A.r.value ps left acc

def continuation (A : Instance) (c : Schedule.Cursor A) (left : ℕ) (acc : List (Vec A.n)) :
    Answer Bool → Comp (Answer (List (Vec A.n)))
  | .error e => Comp.pure (.error e)
  | .ok b => scan A c.pending (left-Costs.fee A) (nextAcc c acc b)

private theorem pay_bind {α β : Type} (k : ℕ) (c : Comp α) (f : α → Comp β) :
    (Comp.pay k c).bind f = Comp.pay k (c.bind f) := Comp.bind_assoc ..

theorem unroll (A : Instance) (c : Schedule.Cursor A) (left : ℕ) (acc : List (Vec A.n)) :
    scan A c.suffix left acc = (decision A c acc.length left).bind (continuation A c left acc) := by
  rw [c.expose]
  change Model.mergeScanWith (Costs.fee A) (Lcap A.n) (bernoulli (q A.n) (attempts A.n A.a.S)) _ _
    ((c.x,c.y)::c.pending) left acc = _
  rw [Model.mergeScanWith,guardWork_def,decision,charged,test]
  by_cases enough : Costs.fee A ≤ left
  · simp only [if_pos enough,pay_bind]
    by_cases hit : eligible A.R.value A.r.value c.x c.y
    · simp only [if_pos hit,andThen,Comp.bind_assoc]
      apply congrArg (Comp.pay _)
      apply congrArg (Comp.bind (bernoulli (q A.n) (attempts A.n A.a.S)))
      funext out
      cases out with
      | error e => simp [continuation,Comp.pure_bind]
      | ok val => cases val <;> by_cases room : acc.length < Lcap A.n <;>
          simp [limit,continuation,scan,nextAcc,appendBelow,guardList,room,Model.mergeScan,Costs.fee]
    · simp [hit,continuation,nextAcc,scan,Model.mergeScan,Costs.fee]
  · simp [enough,continuation,costed]

theorem enough_value (A : Instance) (c : Schedule.Cursor A) (len money : ℕ) (enough : Costs.fee A ≤ money) :
    (decision A c len money).value = (ReportTest.law A c.x c.y).map (limit A.n len) := by
  rw [decision,charged,if_pos enough,Comp.value_pay,ReportTest.law,test]
  split
  · rw [andThen,Comp.value_bind]
    unfold PMF.map
    congr 1; funext x
    cases x <;> simp [limit]
  · rw [Comp.value_pure,PMF.pure_map]; rfl

theorem short_value (A : Instance) (c : Schedule.Cursor A) (len money : ℕ) (short : money < Costs.fee A) :
    (decision A c len money).value = PMF.pure (.error .work) := by
  simp [decision,charged,Nat.not_le.mpr short,costed_value]

private theorem paid {α : Type} (c : Comp α) (price : ℕ) {x : α} {k : ℕ}
    (h : (x,k) ∈ (Comp.pay price c).dist.support) : price ≤ k := by
  change (x,k) ∈ ((Comp.tick price).dist.bind _).support at h
  obtain ⟨u,hu,rest⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
  obtain ⟨z,hz,e⟩ := (PMF.mem_support_map_iff ..).mp rest
  have eqn := congrArg Prod.snd e
  dsimp only at eqn; omega

private theorem witness {α : Type} (c : Comp α) (price money : ℕ) (bad out : α) :
    let d := charged price money c bad
    out ∈ d.value.support → ∃ k, (out,k) ∈ d.dist.support ∧ price ≤ k := by
  dsimp only [charged]
  by_cases h : price ≤ money
  · rw [ite_eq_left h]; intro hs
    obtain ⟨⟨y,k⟩,ent,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    exact ⟨k,ent,paid _ _ ent⟩
  · rw [ite_eq_right h,costed_value]; intro hs
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hs
    exact ⟨price+3,by simp [costed],Nat.le_add_right _ _⟩

private theorem witness_of_eq {α : Type} (law : Comp α) (price money : ℕ) (c : Comp α) (bad : α)
    (equation : law=charged price money c bad) (out : α) (support : out ∈ law.value.support) :
    ∃ k, (out,k) ∈ law.dist.support ∧ price ≤ k := by
  subst law; exact witness c price money bad out support

/-- Every outcome in this iteration pays at least one fee. This includes a
denied work request and a random stop before the list guard. -/
theorem fee_witness (A : Instance) (c : Schedule.Cursor A) (len money : ℕ) (out : Answer Bool)
    (supported : out ∈ (decision A c len money).value.support) :
    ∃ k, (out,k) ∈ (decision A c len money).dist.support ∧ Costs.fee A ≤ k := by
  exact witness_of_eq (decision A c len money) (Costs.fee A) money (test A c len) (.error .work) rfl out supported

theorem lift_cost {α β : Type} (c : Comp α) (f : α → Comp β) {x : α} {y : β} {i j : ℕ}
    (cx : (x,i) ∈ c.dist.support) (fy : (y,j) ∈ (f x).dist.support) :
    (y,i+j) ∈ (c.bind f).dist.support :=
  (PMF.mem_support_bind_iff ..).mpr ⟨(x,i),cx,(PMF.mem_support_map_iff ..).mpr ⟨(y,j),fy,rfl⟩⟩

end LinftySVP.Layered.Main.Impl.Merge.VisitLaw
