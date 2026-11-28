import LinftySVP.Layered.Impl.Prime.Return

/-! The frozen time field takes the supremum over the operation counts for a
fixed output. Even an output reachable on an initial timeout has a supporting
count after rejection of the even candidate 2Y. The ghost argument about
counts does not insert a trial into the physical law. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Model Pilot

private def HasCharge {α : Type} (c : Comp α) (y : α) (fee : ℕ) :=
  ∃ k, (y,k) ∈ c.dist.support ∧ fee ≤ k

private theorem any_count {α : Type} {c : Comp α} {y : α} (hy : y ∈ c.value.support) :
    ∃ k, (y,k) ∈ c.dist.support := by
  obtain ⟨⟨z,k⟩,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact ⟨k,hk⟩

private theorem lift_charge {α β : Type} {c : Comp α} {f : α → Comp β} {x y F}
    (hx : x ∈ c.value.support) (hy : HasCharge (f x) y F) : HasCharge (c.bind f) y F := by
  obtain ⟨i,hi⟩ := any_count hx
  obtain ⟨j,hj,fee⟩ := hy
  exact ⟨i+j,(PMF.mem_support_bind_iff ..).mpr ⟨(x,i),hi,(PMF.mem_support_map_iff ..).mpr
    ⟨(y,j),hj,rfl⟩⟩,by omega⟩

private theorem pay_charge {α : Type} {c : Comp α} {y} (fee : ℕ) (hy : y ∈ c.value.support) :
    HasCharge (Comp.pay fee c) y fee := by
  obtain ⟨j,hj⟩ := any_count hy
  exact ⟨fee+j,(PMF.mem_support_bind_iff ..).mpr ⟨((),fee),(PMF.mem_support_pure_iff ..).mpr rfl,
    (PMF.mem_support_map_iff ..).mpr ⟨(y,j),hj,rfl⟩⟩,by omega⟩

private theorem can_draw {m r : ℕ} (hr : 0 < r) (a : Fin m) : Except.ok a.val ∈ (uniform m r).value.support := by
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  rw [uniform,value_mapC,CoordinateDraw.model_value _ _ hm,PMF.map_comp]
  apply (PMF.mem_support_map_iff ..).mpr
  refine ⟨some a,?_,?_⟩
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    let k := Nat.clog 2 m
    change some a ∈ (FasterSVP.GDD26.cappedReject m k (s+1)).support
    rw [FasterSVP.GDD26.cappedReject]
    apply (PMF.mem_support_bind_iff ..).mpr
    refine ⟨some a,?_,(PMF.mem_support_pure_iff ..).mpr rfl⟩
    rw [PMF.mem_support_iff,FasterSVP.GDD26.rejectionTrial_some _ _ (Nat.le_pow_clog (by decide) m)]
    simp
  · simp only [Function.comp_apply,CoordinateDraw.tag]
    simp [(by omega),a.isLt]

private def attempt (n S Y R : ℕ) : Comp (Answer (Option ℕ)) :=
  andThen (uniform (Y+1) (attempts n S)) fun a =>
    andThen (primeTest n S (Y+a) R) fun pass =>
      Comp.pure (.ok (if pass then some (Y+a) else none))

private def resume (n S Y R k : ℕ) : Answer (Option ℕ) → Comp (Answer ℕ)
  | .error e => Comp.pure (.error e)
  | .ok (some p) => Comp.pay (overhead n S) (Comp.pure (.ok p))
  | .ok none => Comp.pay (overhead n S) (primeLoop n S Y R k)

private theorem unfold_trial (n S Y R k : ℕ) :
    primeLoop n S Y R (k+1) = (attempt n S Y R).bind (resume n S Y R k) := by
  simp only [primeLoop,attempt,andThen,Comp.bind_assoc]
  congr 1
  funext a
  cases a with
  | error e => simp [resume]
  | ok a =>
    dsimp only
    rw [Comp.bind_assoc]
    congr 1
    funext res
    cases res with
    | error e => simp [resume]
    | ok pass => cases pass <;> simp [resume]

private theorem continue_ok {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)} {x y}
    (hx : Except.ok x ∈ c.value.support) (hy : y ∈ (f x).value.support) :
    y ∈ (andThen c f).value.support := by
  rw [andThen,Comp.value_bind]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨Except.ok x,hx,hy⟩

private theorem even_test (n S Y R : ℕ) (lo : 2 ≤ Y) : primeTest n S (Y+Y) R = costed 2 (.ok false) := by
  rw [primeTest,ite_eq_right (by omega),ite_eq_left (Or.inr (by omega))]

private theorem even_reject (n S Y R : ℕ) (lo : 2 ≤ Y) : Except.ok none ∈ (attempt n S Y R).value.support := by
  let sample := uniform (Y+1) (attempts n S)
  have digit : Except.ok Y ∈ sample.value.support := can_draw (m := Y+1) (r := attempts n S)
    (Implementation.ClosureThreshold.attempts_pos n S) ⟨Y,Nat.lt_succ_self _⟩
  have failed : Except.ok false ∈ (primeTest n S (Y+Y) R).value.support := by
    rw [even_test n S Y R lo,costed_value]; simp
  unfold attempt
  refine continue_ok (x := Y) digit ?_
  refine continue_ok (x := false) failed ?_
  exact (Comp.value_pure (Except.ok none : Answer (Option ℕ))) ▸ (PMF.mem_support_pure_iff ..).mpr rfl

private theorem loop_charge (n S Y R k : ℕ) (lo : 2 ≤ Y) {y : Answer ℕ}
    (hy : y ∈ (primeLoop n S Y R (k+2)).value.support) :
    HasCharge (primeLoop n S Y R (k+2)) y (overhead n S) := by
  rw [unfold_trial] at hy ⊢
  rw [Comp.value_bind] at hy
  obtain ⟨x,hx,out⟩ := (PMF.mem_support_bind_iff ..).mp hy
  cases x with
  | error e =>
    have short : y ∈ (primeLoop n S Y R (k+1)).value.support := by
      rw [unfold_trial,Comp.value_bind]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨.error e,hx,out⟩
    exact lift_charge (even_reject n S Y R lo) (pay_charge _ short)
  | ok o =>
    apply lift_charge hx
    cases o <;> apply pay_charge <;> simpa only [resume,Comp.value_pay] using out

private theorem map_charge {α β : Type} (f : α → β) {c : Comp α} {x F}
    (witness : HasCharge c x F) : HasCharge (mapC f c) (f x) F := by
  obtain ⟨i,hi,fee⟩ := witness
  refine ⟨i,(PMF.mem_support_bind_iff ..).mpr ⟨(x,i),hi,(PMF.mem_support_map_iff ..).mpr
    ⟨(f x,0),(PMF.mem_support_pure_iff ..).mpr rfl,?_⟩⟩,fee⟩
  simp

private theorem trials_two (n Y : ℕ) : 2 ≤ primeTrials n Y := by
  have factor : 2 ≤ (n+h n+12)*(addressBits (2*Y)+1) :=
    (show 2 ≤ n+h n+12 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left factor 2)

private theorem many_charge (n S Y R T : ℕ) (lo : 2 ≤ Y) (ht : 2 ≤ T) {z : Answer ℕ}
    (h : z ∈ (primeLoop n S Y R T).value.support) : HasCharge (primeLoop n S Y R T) z (overhead n S) := by
  obtain ⟨k,rfl⟩ : ∃ k, T = k+2 := ⟨T-2,by omega⟩
  exact loop_charge n S Y R k lo h

private theorem mapped_many (n S Y R T : ℕ) (lo : 2 ≤ Y) (ht : 2 ≤ T) {y : List ℤ}
    (hy : y ∈ (mapC encode (primeLoop n S Y R T)).value.support) :
    HasCharge (mapC encode (primeLoop n S Y R T)) y (overhead n S) := by
  rw [value_mapC] at hy
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact map_charge encode (many_charge n S Y R T lo ht hz)

private def Pays (fee : ℕ) (c : Comp (Answer ℕ)) :=
  ∀ y ∈ (mapC encode c).value.support, HasCharge (mapC encode c) y fee

private theorem interval_pays (n S Y R T : ℕ) (lo : 2 ≤ Y) (ht : 2 ≤ T) :
    Pays (overhead n S) (primeLoop n S Y R T) :=
  fun _ hy => mapped_many n S Y R T lo ht hy

theorem search_pays (a : Input) (ell : ℚ) : Pays (overhead a.n a.S) (primeSearch a.B ell) := by
  unfold primeSearch
  exact interval_pays _ _ _ _ _ (primeSearchLower_ge_two a.B ell) (trials_two _ _)

theorem output_charge (a : Input) (ell : ℚ) {y : List ℤ}
    (hy : y ∈ (mapC encode (primeSearch a.B ell)).value.support) :
    ∃ k, (y,k) ∈ (mapC encode (primeSearch a.B ell)).dist.support ∧ overhead a.n a.S ≤ k :=
  search_pays a ell y hy

end LinftySVP.Layered.Main.Impl.Prime
