import LinftySVP.Layered.Impl.Terminal.Table

/-! Cumulative starts and occurrence ranks for stable scattering. Ranks
are indexed by positions, so repeated payloads consume separate cells. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable
open Search Moments

variable {α : Type}

def bucket (key : α → ℕ) (xs : List α) (k : ℕ) := xs.filter (fun a => decide (key a = k))
def start (key : α → ℕ) (xs : List α) (k : ℕ) := (xs.filter fun a => decide (key a < k)).length
def rank (key : α → ℕ) (xs : List α) (k i : ℕ) := (bucket key (xs.take i) k).length
def address (key : α → ℕ) (xs : List α) (i : Fin xs.length) :=
  start key xs (key xs[i.val]) + rank key xs (key xs[i.val]) i.val

@[simp] theorem start_zero (key : α → ℕ) (xs : List α) : start key xs 0 = 0 := by simp [start]

theorem start_succ (key : α → ℕ) (xs : List α) (k : ℕ) :
    start key xs (k+1) = start key xs k + (bucket key xs k).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (List.filter _ (x::xs)).length = (List.filter _ (x::xs)).length + (List.filter _ (x::xs)).length
    unfold start bucket at ih
    simp only [List.filter_cons,decide_eq_true_eq]
    split_ifs <;> simp (config := {failIfUnchanged := false}) only [List.length_cons] <;> omega

theorem start_mono (key : α → ℕ) (xs : List α) : Monotone (start key xs) :=
  monotone_nat_of_le_succ fun i => (start_succ key xs i).symm ▸ Nat.le_add_right _ _

theorem end_le (key : α → ℕ) (xs : List α) (k : ℕ) :
    start key xs k+(bucket key xs k).length ≤ xs.length := by
  rw [← start_succ]
  exact List.length_filter_le ..

theorem rank_succ (key : α → ℕ) (xs : List α) (k i : ℕ) (hi : i < xs.length) :
    rank key xs k (i+1) = rank key xs k i + (if key xs[i] = k then 1 else 0) := by
  unfold rank bucket
  rw [List.take_succ_eq_append_getElem hi,List.filter_append,List.length_append]
  by_cases h : key xs[i] = k <;> simp [h]

theorem rank_mono (key : α → ℕ) (xs : List α) (k : ℕ) : Monotone (rank key xs k) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < xs.length
  · rw [rank_succ key xs k i hi]; omega
  · simp [rank,List.take_of_length_le (by omega : xs.length ≤ i),List.take_of_length_le (by omega : xs.length ≤ i+1)]

theorem address_lt (key : α → ℕ) (xs : List α) (i : Fin xs.length) :
    address key xs i < start key xs (key xs[i.val]) + (bucket key xs (key xs[i.val])).length := by
  have next := rank_succ key xs (key xs[i.val]) i.val i.isLt
  have full := rank_mono key xs (key xs[i.val]) (show i.val+1 ≤ xs.length from i.isLt)
  simp only [eq_self,ite_true] at next
  change _ ≤ (bucket key (xs.take xs.length) _).length at full
  rw [List.take_length] at full
  unfold address
  omega

theorem address_injective (key : α → ℕ) (xs : List α) : Function.Injective (address key xs) := by
  intro i j same
  have interval (u v : Fin xs.length) (lt : key xs[u.val] < key xs[v.val]) : address key xs u < address key xs v := by
    have h := address_lt key xs u
    rw [← start_succ] at h
    exact h.trans_le ((start_mono key xs lt).trans (Nat.le_add_right _ _))
  have eqn : key xs[i.val] = key xs[j.val] := by
    rcases lt_trichotomy (key xs[i.val]) (key xs[j.val]) with h|h|h
    · have := interval i j h; omega
    · exact h
    · have := interval j i h; omega
  have ordered (u v : Fin xs.length) (eqv : key xs[u.val]=key xs[v.val]) (lt : u.val < v.val) :
      address key xs u < address key xs v := by
    have more := rank_succ key xs (key xs[v.val]) u.val u.isLt
    rw [ite_eq_left eqv] at more
    have le := rank_mono key xs (key xs[v.val]) (show u.val+1 ≤ v.val from lt)
    unfold address; rw [eqv]; omega
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := ordered i j eqn h; omega
  · exact h
  · have := ordered j i eqn.symm h; omega

private theorem locate (key : α → ℕ) (xs : List α) (k j : ℕ) (hj : j < (bucket key xs k).length) :
    ∃ i : Fin xs.length, key xs[i.val] = k ∧ rank key xs k i.val = j ∧
      (bucket key xs k)[j]? = some xs[i.val] := by
  induction xs generalizing j with
  | nil => simp [bucket] at hj
  | cons x xs ih =>
    by_cases eqn : key x = k
    · have hb : bucket key (x::xs) k = x :: bucket key xs k := by simp [bucket,eqn]
      rw [hb] at hj ⊢
      cases j with
      | zero => exact ⟨⟨0,by simp⟩,eqn,by simp [rank,bucket],rfl⟩
      | succ t =>
        obtain ⟨i,hi,hr,val⟩ := ih t (by simpa using hj)
        refine ⟨⟨i.val+1,by simp⟩,hi,?_,val⟩
        simpa [rank,bucket,eqn] using congrArg Nat.succ hr
    · have hb : bucket key (x::xs) k = bucket key xs k := by simp [bucket,eqn]
      rw [hb] at hj ⊢
      obtain ⟨i,hi,hr,val⟩ := ih j hj
      refine ⟨⟨i.val+1,by simp⟩,hi,?_,val⟩
      simpa [rank,bucket,eqn] using hr

theorem rank_of_entry (key : α → ℕ) (xs : List α) (k : ℕ) (j : Fin (bucket key xs k).length) :
    ∃ i : Fin xs.length, key xs[i.val] = k ∧ rank key xs k i.val = j.val ∧
      xs[i.val] = (bucket key xs k)[j.val] := by
  obtain ⟨i,eqn,hr,val⟩ := locate key xs k j.val j.isLt
  rw [List.getElem?_eq_getElem j.isLt] at val
  exact ⟨i,eqn,hr,(Option.some.inj val).symm⟩

end LinftySVP.Layered.Main.Impl.Terminal.Stable
