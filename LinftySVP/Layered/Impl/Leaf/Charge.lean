import LinftySVP.Layered.Impl.Leaf.Model

/-! The proposal decision precedes the list guard. The counted form exposes
the fee that every successful proposal has already incurred. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Model
open scoped Classical

def decision {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) : Comp (Answer (Option (Vec n))) :=
  andThen (uniform (proposalModulus d) (attempts n S)) fun rank =>
    let y := point d c rank
    Comp.pay (overhead n S) <| if y ∈ cube (radius d) then
      andThen (bernoulli (retention d) (attempts n S)) fun keep =>
        costed (overhead n S) (.ok (if keep then some y else none))
    else Comp.pure (.ok none)

def applyDecision {n : ℕ} (xs : List (Vec n)) :
    Answer (Option (Vec n)) → Answer (List (Vec n))
  | .error e => .error e
  | .ok none => .ok xs
  | .ok (some y) => (guardList xs.length (Lcap n)).map (fun _ => xs++[y])

theorem appendStep_decision {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n)) :
    appendStep S d c xs = mapC (applyDecision xs) (decision S d c) := by
  unfold appendStep decision mapC andThen
  rw [Comp.bind_assoc]
  congr 1
  funext proposed
  cases proposed with
  | error e => simp [applyDecision]
  | ok rank =>
    let y := point d c rank
    change Comp.pay _ (if y ∈ cube (radius d) then _ else _) =
      (Comp.pay _ (if y ∈ cube (radius d) then _ else _)).bind _
    simp only [Comp.pay,Comp.bind_assoc]
    congr 1
    funext u
    by_cases inside : y ∈ cube (radius d)
    · simp only [inside,ite_true,Comp.bind_assoc]
      congr 1
      funext retained
      cases retained with
      | error e => simp [applyDecision]
      | ok b => cases b <;> simp [applyDecision,costed]
    · simp [inside,applyDecision]

private theorem bind_mem {α β : Type} {f : α → Comp β} {c : Comp α}
    {b : β} {k : ℕ} :
    (b,k) ∈ (c.bind f).dist.support ↔
      ∃ a i j, (a,i) ∈ c.dist.support ∧ (b,j) ∈ (f a).dist.support ∧ k=i+j := by
  constructor
  · intro hb
    obtain ⟨⟨a,i⟩,ha,hb⟩ := (PMF.mem_support_bind_iff ..).mp hb
    obtain ⟨⟨z,j⟩,hz,he⟩ := (PMF.mem_support_map_iff ..).mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨a,i,j,ha,hz,rfl⟩
  · rintro ⟨a,i,j,ha,hb,rfl⟩
    exact (PMF.mem_support_bind_iff ..).mpr ⟨(a,i),ha,(PMF.mem_support_map_iff ..).mpr ⟨(b,j),hb,rfl⟩⟩

private theorem pay_mem {α : Type} {c : Comp α} {a : α} {p k : ℕ} :
    (a,k) ∈ (Comp.pay p c).dist.support ↔ ∃ j, (a,j) ∈ c.dist.support ∧ k=p+j := by
  rw [Comp.pay,bind_mem]
  constructor
  · rintro ⟨u,i,j,hi,hj,rfl⟩
    cases u
    have e : i = p := congrArg Prod.snd ((PMF.mem_support_pure_iff ..).mp hi)
    exact ⟨j,hj,by rw [e]⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(),p,j,(PMF.mem_support_pure_iff ..).mpr rfl,hj,rfl⟩

theorem count_lt_listCap {r a d c} (node : NodeAt r a d 0 c) :
    ⌈proposals d⌉₊ < Lcap a.n := by
  have power : 4 ≤ 2^(2*h a.n) := by
    have two := h_ge_two a.n
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*h a.n by omega)
  have high := Nat.mul_le_mul_left (N a.n) power
  change N a.n*4 ≤ Lcap a.n at high
  have Np := N_pos a.n
  have bound := (proposal_count node).2
  omega

private theorem step_success {n S : ℕ} {d : GridData n} {c : Vec n}
    {xs ys : List (Vec n)} {k : ℕ} (ok : (Except.ok ys,k) ∈ (appendStep S d c xs).dist.support) :
    overhead n S ≤ k ∧ ys.length ≤ xs.length+1 := by
  rw [appendStep_decision,mapC,bind_mem] at ok
  obtain ⟨ans,i,j,hs,hj,rfl⟩ := ok
  obtain ⟨eq,j0⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hj)
  have paid {choice : Option (Vec n)}
      (hs : (Except.ok choice,i) ∈ (decision S d c).dist.support) : overhead n S ≤ i := by
    rw [decision,andThen,bind_mem] at hs
    obtain ⟨rank,u,v,_,rec,rfl⟩ := hs
    cases rank with
    | error e =>
      have no : Except.ok choice = Except.error e :=
        congrArg Prod.fst ((PMF.mem_support_pure_iff ..).mp rec)
      cases no
    | ok _ =>
      obtain ⟨_,_,rfl⟩ := pay_mem.mp rec
      omega
  cases ans with
  | error e => cases eq
  | ok ans =>
    refine ⟨by have := paid hs; omega,?_⟩
    cases ans with
    | none =>
      change Except.ok ys = Except.ok xs at eq
      obtain rfl := Except.ok.inj eq
      omega
    | some y =>
      by_cases h : xs.length < Lcap n
      · simp only [applyDecision,guardList,h,ite_true,Except.map,Except.ok.injEq] at eq
        subst ys
        simp
      · simp [applyDecision,guardList,h,Except.map] at eq

theorem appendLoop_success {n S : ℕ} {d : GridData n} {c : Vec n}
    (t : ℕ) {xs ys : List (Vec n)} {k : ℕ} (ok : (Except.ok ys,k) ∈ (appendLoop S d c t xs).dist.support) :
    t*overhead n S ≤ k ∧ ys.length ≤ xs.length+t := by
  induction t generalizing xs ys k with
  | zero =>
    obtain rfl := Except.ok.inj (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).mp ok))
    simp
  | succ t ih =>
    rw [appendLoop,andThen,bind_mem] at ok
    obtain ⟨a,i,j,ha,hj,rfl⟩ := ok
    cases a with
    | error e =>
      have no : Except.ok ys = Except.error e := congrArg Prod.fst ((PMF.mem_support_pure_iff ..).mp hj)
      cases no
    | ok xs' =>
      obtain ⟨fee,len⟩ := step_success ha
      obtain ⟨rest,extra⟩ := ih hj
      simp only [Nat.succ_mul]
      omega

theorem successful_leaf_charge {n S : ℕ} {d : GridData n} {c : Vec n}
    {ys : List (Vec n)} {k : ℕ} (ok : (Except.ok ys,k) ∈ (leaf S d c).dist.support) :
    3+⌈proposals d⌉₊*overhead n S ≤ k := by
  rw [leaf_eq_appendLoop,pay_mem] at ok
  obtain ⟨j,hj,rfl⟩ := ok
  exact Nat.add_le_add_left (appendLoop_success _ hj).1 _

private theorem uniform_zero {m r : ℕ} (pos : 0 < m) (tries : 0 < r) :
    Except.ok 0 ∈ (uniform m r).value.support := by
  let i : Fin m := ⟨0,pos⟩
  have test : some i ∈ (FasterSVP.GDD26.rejectionTrial m (Nat.clog 2 m)).support := by
    rw [PMF.mem_support_iff,FasterSVP.GDD26.rejectionTrial_some _ _
      (FasterSVP.GDD26.rejection_bit_range m pos).1]
    simp
  have ret : some i ∈ (Random.boundedUniform m r).support := by
    obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero tries.ne'
    rw [e,Random.boundedUniform,FasterSVP.GDD26.cappedReject]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨some i,test,(PMF.mem_support_pure_iff ..).mpr rfl⟩
  rw [uniform,value_mapC,Pilot.CoordinateDraw.model_value _ _ pos,PMF.map_comp]
  refine (PMF.mem_support_map_iff ..).mpr ⟨some i,ret,?_⟩
  change (if (0 : ℤ) < 1 ∧ (1 : ℤ).toNat-1 < m then _ else _) = _
  rw [ite_eq_left (show (0 : ℤ) < 1 ∧ (1 : ℤ).toNat-1 < m from ⟨by decide,pos⟩)]
  rfl

private theorem bernoulli_ok (p : ℚ) {r : ℕ} (tries : 0 < r) :
    Except.ok (decide (0 < p.num.natAbs)) ∈ (Model.bernoulli p r).value.support := by
  rw [Model.bernoulli,andThen,Comp.value_bind]
  refine (PMF.mem_support_bind_iff ..).mpr ⟨.ok 0,uniform_zero p.den_pos tries,?_⟩
  simp [costed]

private theorem decision_ok {n S : ℕ} (d : GridData n) (c : Vec n)
    (positive : 0 < proposalModulus d) :
    ∃ out i, (Except.ok out,i) ∈ (decision S d c).dist.support := by
  have tries := Implementation.ClosureThreshold.attempts_pos n S
  have success : ∃ out, Except.ok out ∈ (decision S d c).value.support := by
    rw [decision,andThen,Comp.value_bind]
    let y := point d c 0
    by_cases inside : y ∈ cube (radius d)
    · let b := decide (0 < (retention d).num.natAbs)
      refine ⟨if b then some y else none,(PMF.mem_support_bind_iff ..).mpr
        ⟨.ok 0,uniform_zero positive tries,?_⟩⟩
      dsimp only
      rw [Comp.value_pay,ite_eq_left inside,andThen,Comp.value_bind]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨Except.ok b,bernoulli_ok _ tries,by simp [costed,y]⟩
    · refine ⟨none,(PMF.mem_support_bind_iff ..).mpr ⟨.ok 0,uniform_zero positive tries,?_⟩⟩
      dsimp only
      rw [Comp.value_pay,ite_eq_right inside]
      simp
  obtain ⟨v,hv⟩ := success
  obtain ⟨⟨ret,i⟩,hi,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  exact ⟨v,i,hi⟩

private theorem step_error {n S : ℕ} {d : GridData n} {c : Vec n} {xs : List (Vec n)}
    {k : ℕ} (h : (Except.error .random,k) ∈ (appendStep S d c xs).dist.support) :
    (Except.error .random,k) ∈ (decision S d c).dist.support := by
  rw [appendStep_decision,mapC,bind_mem] at h
  obtain ⟨ans,i,j,hi,hj,rfl⟩ := h
  obtain ⟨eq,j0⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hj)
  subst j
  simp only [Nat.add_zero]
  cases ans with
  | error e =>
    change Except.error Stop.random = Except.error e at eq
    obtain rfl := Except.error.inj eq
    exact hi
  | ok o =>
    cases o with
    | none => cases eq
    | some y =>
      by_cases b : xs.length < Lcap n <;> simp [applyDecision,guardList,b,Except.map] at eq

private theorem loop_error {n S : ℕ} {d : GridData n} {c : Vec n}
    (t : ℕ) {xs : List (Vec n)} {k : ℕ}
    (h : (Except.error .random,k) ∈ (appendLoop S d c t xs).dist.support) :
    ∃ i, (Except.error .random,i) ∈ (decision S d c).dist.support := by
  induction t generalizing xs k with
  | zero =>
    have eq : Except.error Stop.random = Except.ok xs := congrArg Prod.fst ((PMF.mem_support_pure_iff ..).mp h)
    cases eq
  | succ t ih =>
    rw [appendLoop,andThen,bind_mem] at h
    obtain ⟨ans,i,j,hi,hj,rfl⟩ := h
    cases ans with
    | error e =>
      obtain rfl := Except.error.inj (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).mp hj))
      exact ⟨i,step_error hi⟩
    | ok o => exact ih hj

private theorem delayed {n S : ℕ} {d : GridData n} {c : Vec n}
    (mpos : 0 < proposalModulus d) {lastFee : ℕ}
    (stop : (Except.error .random,lastFee) ∈ (decision S d c).dist.support)
    (t : ℕ) {xs : List (Vec n)} (cap : xs.length+(t+1) ≤ Lcap n) :
    ∃ i, (Except.error .random,i) ∈ (appendLoop S d c (t+1) xs).dist.support ∧ t*overhead n S ≤ i := by
  have step_stop (zs : List (Vec n)) : (Except.error .random,lastFee) ∈ (appendStep S d c zs).dist.support := by
    rw [appendStep_decision,mapC,bind_mem]
    exact ⟨.error .random,lastFee,0,stop,(PMF.mem_support_pure_iff ..).mpr rfl,(Nat.add_zero _).symm⟩
  induction t generalizing xs with
  | zero =>
    refine ⟨lastFee,?_,by omega⟩
    rw [appendLoop,andThen,bind_mem]
    exact ⟨.error .random,lastFee,0,step_stop xs,(PMF.mem_support_pure_iff ..).mpr rfl,(Nat.add_zero _).symm⟩
  | succ t ih =>
    obtain ⟨o,fee,good⟩ := decision_ok (S := S) d c mpos
    have room : xs.length < Lcap n := by omega
    obtain ⟨ys,value⟩ : ∃ ys, applyDecision xs (.ok o) = .ok ys := by
      cases o with
      | none => exact ⟨xs,rfl⟩
      | some y => exact ⟨xs++[y],by simp [applyDecision,guardList,room,Except.map]⟩
    have hx : (Except.ok ys,fee) ∈ (appendStep S d c xs).dist.support := by
      rw [appendStep_decision,mapC,bind_mem]
      exact ⟨.ok o,fee,0,good,(PMF.mem_support_pure_iff ..).mpr (by rw [value]),(Nat.add_zero _).symm⟩
    obtain ⟨cost,length⟩ := step_success hx
    have bound : ys.length+(t+1) ≤ Lcap n := by omega
    obtain ⟨j,next,charge⟩ := ih bound
    refine ⟨fee+j,?_,?_⟩
    · rw [appendLoop,andThen,bind_mem]
      exact ⟨.ok ys,fee,j,hx,next,rfl⟩
    · rw [Nat.succ_mul]; omega

/-- The same timeout output has a supported path with all earlier
proposals successful, so its conditional charge includes those fees. -/
theorem timeout_leaf_charge {r a d c} (node : NodeAt r a d 0 c)
    (reachable : Except.error .random ∈ (leaf a.S d c).value.support) :
    ∃ k, (Except.error .random,k) ∈ (leaf a.S d c).dist.support ∧
      3+(⌈proposals d⌉₊-1)*overhead a.n a.S ≤ k := by
  obtain ⟨⟨res,j⟩,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp reachable
  rw [leaf_eq_appendLoop,pay_mem] at hj
  obtain ⟨cost,run,_⟩ := hj
  let count := ⌈proposals d⌉₊
  have pos : 0 < count := (proposal_count node).1
  have beyond : count ≤ Lcap a.n := (count_lt_listCap node).le
  obtain ⟨i,err⟩ := loop_error count run
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨k,hk,paid⟩ := delayed (proposalModulus_positive node) err t (xs := [])
    (by simpa [e] using beyond)
  refine ⟨3+k,?_,?_⟩
  · rw [leaf_eq_appendLoop,pay_mem]
    exact ⟨k,by simpa only [show ⌈proposals d⌉₊ = t+1 from e] using hk,rfl⟩
  · change 3+(count-1)*overhead a.n a.S ≤ 3+k
    simp only [e,Nat.succ_sub_one]
    omega

end LinftySVP.Layered.Main.Impl.Leaf
