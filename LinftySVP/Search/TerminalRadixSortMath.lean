import LinftySVP.Search.TerminalRadix

/-! Stable radix sorting specification. Every round is a binary pass over
whole occurrence records; the charged implementation is proved separately. -/

noncomputable section
namespace LinftySVP.Search.Terminal.Radix

def pass (D : ℤ) (xs : List Record) : List Record := bucket D false xs ++ bucket D true xs

def rounds : ℕ → List Record → List Record
  | 0, xs => xs
  | k+1, xs => pass ((2:ℤ)^k) (rounds k xs)

theorem pass_perm (D : ℤ) (xs : List Record) : (pass D xs).Perm xs := buckets_perm D xs
theorem rounds_perm (k : ℕ) (xs : List Record) : (rounds k xs).Perm xs := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (pass_perm _ _).trans ih

theorem rounds_length (k : ℕ) (xs : List Record) : (rounds k xs).length = xs.length :=
  (rounds_perm k xs).length_eq

theorem bucket_key_filter (D key : ℤ) (b : Bool) (xs : List Record) :
    (bucket D b xs).filter (fun x => decide (x.key = key)) =
      if (key/D)%2 = (if b then 1 else 0) then xs.filter (fun x => decide (x.key = key)) else [] := by
  induction xs with
  | nil => simp [bucket]
  | cons x xs ih =>
      by_cases hx : x.key = key
      · simp [bucket,List.filter_cons,hx,digit] at ih ⊢
        split_ifs <;> simp_all
      · have hx' : ¬key = x.key := Ne.symm hx
        simp [bucket,List.filter_cons,hx,hx',digit] at ih ⊢
        split_ifs <;> simp_all

theorem pass_stable (D key : ℤ) (xs : List Record) :
    (pass D xs).filter (fun x => decide (x.key = key)) = xs.filter (fun x => decide (x.key = key)) := by
  unfold pass
  rw [List.filter_append,bucket_key_filter,bucket_key_filter]
  have h : (key/D)%2 = 0 ∨ (key/D)%2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem rounds_stable (k : ℕ) (key : ℤ) (xs : List Record) :
    (rounds k xs).filter (fun x => decide (x.key = key)) = xs.filter (fun x => decide (x.key = key)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rounds,pass_stable,ih]

theorem remainder_split (key D : ℤ) (hD : 0 < D) :
    key%(2*D) = key%D+((key/D)%2)*D := by
  have hrem0 := Int.emod_nonneg key (by omega : D ≠ 0)
  have hremlt := Int.emod_lt_of_pos key hD
  have hbit0 := Int.emod_nonneg (key/D) (by decide : (2:ℤ) ≠ 0)
  have hbitlt := Int.emod_lt_of_pos (key/D) (by decide : (0:ℤ) < 2)
  have hdiv := Int.emod_add_ediv_mul key D
  have he : key = key%D+((key/D)%2)*D+(key/D/2)*(2*D) := by
    nlinarith [congrArg (fun x : ℤ => x*D) (Int.emod_add_ediv_mul (key/D) 2)]
  calc
    _ = (key%D+((key/D)%2)*D+(key/D/2)*(2*D))%(2*D) := congrArg (fun x => x%(2*D)) he
    _ = _ := by rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by positivity) (by nlinarith)]

def LowSorted (D : ℤ) (xs : List Record) : Prop := xs.Pairwise (fun x y => x.key%D ≤ y.key%D)

theorem pass_sorted (D : ℤ) (xs : List Record) (hD : 0 < D) (hs : LowSorted D xs) :
    LowSorted (2*D) (pass D xs) := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · have h := hs.filter (fun x => decide (digit D x = 0))
    apply List.Pairwise.imp_of_mem _ h
    intro x y hx hy hxy
    have hx := (List.mem_filter.mp hx).2
    have hy := (List.mem_filter.mp hy).2
    simp only [decide_eq_true_eq] at hx hy
    rw [remainder_split x.key D hD,remainder_split y.key D hD]
    change x.key%D+digit D x*D ≤ y.key%D+digit D y*D
    rw [hx,hy]
    simpa using hxy
  · have h := hs.filter (fun x => decide (digit D x = 1))
    apply List.Pairwise.imp_of_mem _ h
    intro x y hx hy hxy
    have hx := (List.mem_filter.mp hx).2
    have hy := (List.mem_filter.mp hy).2
    simp only [decide_eq_true_eq] at hx hy
    rw [remainder_split x.key D hD,remainder_split y.key D hD]
    change x.key%D+digit D x*D ≤ y.key%D+digit D y*D
    rw [hx,hy]
    omega
  · intro x hx y hy
    have hx := (List.mem_filter.mp hx).2
    have hy := (List.mem_filter.mp hy).2
    change decide (digit D x=0) = true at hx
    change decide (digit D y=1) = true at hy
    simp only [decide_eq_true_eq] at hx hy
    rw [remainder_split x.key D hD,remainder_split y.key D hD]
    change x.key%D+digit D x*D ≤ y.key%D+digit D y*D
    rw [hx,hy]
    have hxl := Int.emod_lt_of_pos x.key hD
    have hy0 := Int.emod_nonneg y.key (by omega : D ≠ 0)
    omega

theorem rounds_lowSorted (k : ℕ) (xs : List Record) : LowSorted ((2:ℤ)^k) (rounds k xs) := by
  induction k with
  | zero =>
      change xs.Pairwise (fun x y => x.key%1 ≤ y.key%1)
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons (by intro y hy; simp) ih
  | succ k ih =>
      have h := pass_sorted ((2:ℤ)^k) (rounds k xs) (by positivity) ih
      simpa only [rounds,pow_succ,mul_comm] using h

theorem rounds_sorted (k : ℕ) (xs : List Record)
    (hb : ∀ x ∈ xs, 0 ≤ x.key ∧ x.key < (2:ℤ)^k) :
    (rounds k xs).Pairwise (fun x y => x.key ≤ y.key) := by
  apply List.Pairwise.imp_of_mem _ (rounds_lowSorted k xs)
  intro x y hx hy hxy
  have hx := hb x ((rounds_perm k xs).mem_iff.mp hx)
  have hy := hb y ((rounds_perm k xs).mem_iff.mp hy)
  simpa only [Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2] using hxy

end LinftySVP.Search.Terminal.Radix
