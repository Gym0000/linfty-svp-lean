import LinftySVP.Layered.Impl.Leaf.Charge
import LinftySVP.Layered.Impl.Leaf.Draw

/-! On the original node domain a leaf reaches only a normal list or a
random timeout. The coefficient of the overhead is valid for each encoded
output separately, including a timeout reached on the first draw. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.OutputCharge

open Algorithm Structured Model
open scoped Classical
open private bind_mem from LinftySVP.Layered.Impl.Leaf.Charge

private theorem uniform_stop {m t : ℕ} {e : Stop}
    (h : Except.error e ∈ (uniform m t).value.support) : e = .random := by
  rw [Draw.uniform_value] at h
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_map_iff ..).mp h
  unfold Draw.decodeUniform at hz
  split at hz
  · cases hz
  · exact (Except.error.inj hz).symm

private theorem coin_stop {p : ℚ} {t : ℕ} {e : Stop}
    (h : Except.error e ∈ (Model.bernoulli p t).value.support) : e = .random := by
  rw [Model.bernoulli,andThen,Comp.value_bind] at h
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff ..).mp h
  cases x with
  | error er =>
    have eq : (Except.error e : Answer Bool) = Except.error er := by
      exact (PMF.mem_support_pure_iff _ _).mp (by simpa using hy)
    obtain rfl := Except.error.inj eq
    exact uniform_stop hx
  | ok k => simp [costed_value] at hy

private theorem decision_stop {n S : ℕ} {d : GridData n} {c : Vec n} {e : Stop}
    (h : Except.error e ∈ (decision S d c).value.support) : e = .random := by
  rw [decision,andThen,Comp.value_bind] at h
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff ..).mp h
  cases x with
  | error er =>
    have eq : (Except.error e : Answer (Option (Vec n))) = Except.error er := by
      exact (PMF.mem_support_pure_iff _ _).mp (by simpa using hy)
    obtain rfl := Except.error.inj eq
    exact uniform_stop hx
  | ok k =>
    rw [Comp.value_pay] at hy
    by_cases h : point d c k ∈ cube (radius d)
    · simp only [h,ite_true,andThen,Comp.value_bind] at hy
      obtain ⟨r,hr,out⟩ := (PMF.mem_support_bind_iff ..).mp hy
      cases r with
      | error er =>
        have eq : (Except.error e : Answer (Option (Vec n))) = Except.error er := by
          exact (PMF.mem_support_pure_iff _ _).mp (by simpa using out)
        obtain rfl := Except.error.inj eq
        exact coin_stop hr
      | ok keep => simp [costed_value] at out
    · simp [h] at hy

private theorem step {n S : ℕ} {d : GridData n} {c : Vec n} {xs : List (Vec n)}
    (hc : xs.length < Lcap n) {out : Answer (List (Vec n))}
    (h : out ∈ (appendStep S d c xs).value.support) :
    (∃ ys, out = .ok ys ∧ ys.length ≤ xs.length+1) ∨ out = .error .random := by
  rw [appendStep_decision,value_mapC] at h
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  cases a with
  | error e =>
    exact Or.inr (by rw [decision_stop ha]; rfl)
  | ok o =>
    cases o with
    | none => exact Or.inl ⟨xs,rfl,by omega⟩
    | some v => exact Or.inl ⟨xs++[v],by simp [applyDecision,guardList,hc,Except.map],by simp⟩

private theorem loop {n S : ℕ} {d : GridData n} {c : Vec n}
    (t : ℕ) {xs : List (Vec n)} (room : xs.length+t ≤ Lcap n)
    {out : Answer (List (Vec n))} (h : out ∈ (appendLoop S d c t xs).value.support) :
    (∃ ys, out = .ok ys) ∨ out = .error .random := by
  induction t generalizing xs with
  | zero => exact Or.inl ⟨xs,(PMF.mem_support_pure_iff ..).mp (by simpa [appendLoop] using h)⟩
  | succ t ih =>
    rw [appendLoop,andThen,Comp.value_bind] at h
    obtain ⟨b,hb,bc⟩ := (PMF.mem_support_bind_iff ..).mp h
    rcases step (by omega) hb with ⟨ys,rfl,len⟩|rfl
    · exact ih (by omega) bc
    · exact Or.inr ((PMF.mem_support_pure_iff ..).mp (by simpa using bc))

theorem supported {r a d c} (node : NodeAt r a d 0 c) {out : Answer (List (Vec a.n))}
    (h : out ∈ (leaf a.S d c).value.support) : (∃ ys, out = .ok ys) ∨ out = .error .random := by
  rw [leaf_eq_appendLoop,Comp.value_pay] at h
  exact loop _ (by simpa using (count_lt_listCap node).le) h

theorem witness {r a d c} (node : NodeAt r a d 0 c) {out : Answer (List (Vec a.n))}
    (h : out ∈ (leaf a.S d c).value.support) :
    ∃ k, (out,k) ∈ (leaf a.S d c).dist.support ∧
      3+(⌈proposals d⌉₊-1)*overhead a.n a.S ≤ k := by
  rcases supported node h with ⟨ys,rfl⟩|rfl
  · obtain ⟨⟨ans,k⟩,hk,he⟩ := (PMF.mem_support_map_iff ..).mp h
    change ans = .ok ys at he
    subst ans
    have fee := successful_leaf_charge hk
    have low := Nat.mul_le_mul_right (overhead a.n a.S) (Nat.sub_le ⌈proposals d⌉₊ 1)
    exact ⟨k,hk,by omega⟩
  · exact timeout_leaf_charge node h

theorem wire_witness {r a d c} (node : NodeAt r a d 0 c) {out : List ℤ}
    (h : out ∈ (mapC (answerWords listWords) (leaf a.S d c)).value.support) :
    ∃ k, (out,k) ∈ (mapC (answerWords listWords) (leaf a.S d c)).dist.support ∧
      3+(⌈proposals d⌉₊-1)*overhead a.n a.S ≤ k := by
  rw [value_mapC] at h
  obtain ⟨ans,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  obtain ⟨k,hk,low⟩ := witness node ha
  refine ⟨k,?_,low⟩
  rw [mapC,bind_mem]
  exact ⟨ans,k,0,hk,(PMF.mem_support_pure_iff ..).mpr rfl,(Nat.add_zero _).symm⟩

end LinftySVP.Layered.Main.Impl.Leaf.OutputCharge
