import LinftySVP.Layered.Impl.ExactSmall.Score

/-! Removing a single positive common denominator from all probes preserves
their exact order and the identity of the first minimizer. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm C5

def Scaled {n} (A : Mat n n) (H : Fin n → Fin n → ℤ) (D : ℕ) :=
  ∀ i j, (H i j : ℚ) = D * A i j

theorem rowSum_scaled {n} {A : Mat n n} {H D} (table : Scaled A H D) (c : C14.Code n) (i : Fin n) :
    (rowSum (C14.radix n) (C14.radius n) (List.ofFn (H i)) c.val : ℚ) =
      D * (C14.sample A c).point i := by
  rw [rowSum_digits,C14.sample_point]
  unfold Scaled at table
  simp [C5.position,Matrix.mulVec,dotProduct,table,Finset.mul_sum,mul_assoc]

private theorem score_ge {n R q} {rows : List (Fin n → ℤ)} (f : Fin n → ℤ) (h : f ∈ rows) :
    (rowSum (2*R+1) R (List.ofFn f) q).natAbs ≤ score R q rows := by
  induction rows with
  | nil => simp at h
  | cons g gs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left .. 
    · exact (ih h).trans (le_max_right ..)

private theorem score_or_mem {n} (R q : ℕ) (rows : List (Fin n → ℤ)) :
    score R q rows = 0 ∨ ∃ f ∈ rows, score R q rows = (rowSum (2*R+1) R (List.ofFn f) q).natAbs := by
  induction rows with
  | nil => exact Or.inl rfl
  | cons f fs ih =>
    by_cases le : score R q fs ≤ (rowSum (2*R+1) R (List.ofFn f) q).natAbs
    · exact Or.inr ⟨f,by simp,max_eq_left le⟩
    · obtain z|⟨g,hg,e⟩ := ih
      · omega
      · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,(max_eq_right (le_of_not_ge le)).trans e⟩

theorem score_scaled {n} {A : Mat n n} {H D} (table : Scaled A H D) (positive : 0 < D)
    (c : C14.Code n) :
    (C14.sample A c).score = (score (C14.radius n) c.val (List.ofFn H) : ℚ) / D := by
  let val := fun i => (rowSum (C14.radix n) (C14.radius n) (List.ofFn (H i)) c.val).natAbs
  let total := score (C14.radius n) c.val (List.ofFn H)
  have dpos : 0 < (D : ℚ) := Nat.cast_pos.mpr positive
  have coordinate (i : Fin n) : |(C14.sample A c).point i| = (val i : ℚ)/D := by
    apply (eq_div_iff dpos.ne').mpr
    have eqn := congrArg abs (rowSum_scaled table c i)
    simp only [abs_mul,abs_of_pos dpos] at eqn
    simpa only [val,Nat.cast_natAbs,Int.cast_abs,mul_comm] using eqn.symm
  let top : ℚ≥0 := ⟨(total : ℚ)/D,by positivity⟩
  change (rationalNorm (C14.sample A c).point : ℚ) = (top : ℚ)
  apply le_antisymm
  · apply NNRat.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply NNRat.coe_le_coe.mp
    change |(C14.sample A c).point i| ≤ (total : ℚ)/D
    rw [coordinate]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (score_ge (H i) (List.mem_ofFn.mpr ⟨i,rfl⟩))) dpos.le
  · obtain zero|⟨f,hf,e⟩ := score_or_mem (C14.radius n) c.val (List.ofFn H)
    · change ((total : ℕ) : ℚ)/D ≤ _
      change total = 0 at zero
      simp [zero]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      change total = val i at e
      change (total : ℚ)/D ≤ _
      rw [e,← coordinate]
      exact NNRat.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n =>
        (⟨|(C14.sample A c).point j|,abs_nonneg _⟩ : ℚ≥0)) (Finset.mem_univ i))

def select (R : ℕ) {n} (rows : List (Fin n → ℤ)) (best trial : ℕ) :=
  if 0 < score R trial rows ∧ score R trial rows < score R best rows then trial else best

theorem select_visit {n} {A : Mat n n} {H D} (table : Scaled A H D) (positive : 0 < D)
    (best trial : C14.Code n) :
    select (C14.radius n) (List.ofFn H) best.val trial.val = (C14.visit A best trial).out.val := by
  have pos : 0 < (D : ℚ) := Nat.cast_pos.mpr positive
  change (if _ then _ else _) = (if 0 < (C14.sample A trial).score ∧
    (C14.sample A trial).score < (C14.sample A best).score then trial else best).val
  rw [score_scaled table positive trial,score_scaled table positive best]
  simp only [div_pos_iff_of_pos_right pos,div_lt_div_iff_of_pos_right pos,Nat.cast_pos,Nat.cast_lt]
  split <;> simp_all

private theorem geometric (R b m : ℕ) (h : b = 2*R+1) :
    2*(∑ i : Fin m, R*b^i.val) + 1 = b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,Fin.val_last,pow_succ]
    simp only [Fin.val_castSucc]
    rw [Nat.mul_add,show 2*(∑ i : Fin m, R*b^i.val) + 2*(R*b^m) + 1 =
      (2*(∑ i : Fin m, R*b^i.val)+1) + 2*(R*b^m) by omega,ih]
    rw [h]; ring

/-- The all-central code is (M-1)/2. Raising its low digit by one chooses
the first column, including when later codes have the same norm. -/
theorem seed_val {n} (positive : 0 < n) : (C14.seed n).val = (C14.count n - 1)/2 + 1 := by
  let b := C14.radix n
  let R := C14.radius n
  have geo := geometric R b n rfl
  let o : Fin n := ⟨0,positive⟩
  have low (i : Fin n) : (i.val = 0) ↔ i = o := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  simp only [C14.seed,finFunctionFinEquiv_apply,Nat.add_mul,Finset.sum_add_distrib]
  have one : (∑ i : Fin n, (if i.val = 0 then 1 else 0) * b ^ i.val) = 1 := by
    rw [Finset.sum_eq_single o]
    · simp [o]
    · intro j _ ne
      simp [(low j).not.mpr ne]
    · simp
  change (∑ i : Fin n, R*b^i.val) + (∑ i : Fin n, (if i.val = 0 then 1 else 0)*b^i.val) =
    (b^n-1)/2+1
  rw [one]
  omega

end LinftySVP.Layered.Main.Impl.ExactSmall
