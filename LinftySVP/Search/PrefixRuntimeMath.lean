import LinftySVP.Search.PrefixRuntimeScheduler

/-! Exact row-major correspondence between the fixed runtime layer builder
and the finite coordinate prefix tables, including each paper T_k layer. -/

open LinftySVP.Search

namespace LinftySVP.Search.PrefixRuntimeScheduler

theorem coordinate_shift (s stride block q : ℕ) (f : ℕ → ℕ)
    (hd : 0 < stride) (_hb : 0 < block) (hdiv : s * stride ∣ block) :
    ∀ a < block, RuntimePrefix.coordinateValue s stride f (q * block + a) =
      RuntimePrefix.coordinateValue s stride (fun x => f (q * block + x)) a := by
  intro a ha
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have hdigit : ((q * block + a) / stride) % s = (a / stride) % s := by
      obtain ⟨k, hk⟩ := hdiv
      have he : q * block = (q * k * s) * stride := by rw [hk]; ring
      rw [he, Nat.mul_comm (q * k * s) stride, Nat.mul_add_div hd]
      simp [Nat.add_mod]
    by_cases hc : 0 < (a / stride) % s
    · rw [RuntimePrefix.coordinateValue_positive _ _ _ _ hd (by rwa [hdigit]),
        RuntimePrefix.coordinateValue_positive _ _ _ _ hd hc]
      have hle := RuntimePrefix.stride_le_index s stride a hc
      have he : q * block + a - stride = q * block + (a - stride) := by omega
      rw [he, ih (a - stride) (Nat.sub_lt (by omega) hd) (by omega)]
    · have hz : (a / stride) % s = 0 := by omega
      rw [RuntimePrefix.coordinateValue_zero _ _ _ _ (by rw [hdigit, hz]),
        RuntimePrefix.coordinateValue_zero _ _ _ _ hz]

theorem coordinate_congr (s stride : ℕ) (f g : ℕ → ℕ) (a : ℕ)
    (hd : 0 < stride) (hfg : ∀ j ≤ a, f j = g j) :
    RuntimePrefix.coordinateValue s stride f a = RuntimePrefix.coordinateValue s stride g a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hc : 0 < (a / stride) % s
    · rw [RuntimePrefix.coordinateValue_positive _ _ _ _ hd hc,
        RuntimePrefix.coordinateValue_positive _ _ _ _ hd hc, hfg a le_rfl]
      have hle := RuntimePrefix.stride_le_index s stride a hc
      rw [ih (a - stride) (Nat.sub_lt (by omega) hd) (by intro j hj; exact hfg j (by omega))]
    · have hz : (a / stride) % s = 0 := by omega
      rw [RuntimePrefix.coordinateValue_zero _ _ _ _ hz,
        RuntimePrefix.coordinateValue_zero _ _ _ _ hz, hfg a le_rfl]

theorem layers_shift (s d q : ℕ) (f : ℕ → ℕ) (hs : 0 < s) :
    ∀ k ≤ d, ∀ a < s ^ d,
      layerValues s f k (q * s ^ d + a) =
        layerValues s (fun j => f (q * s ^ d + j)) k a := by
  intro k hk
  induction k with
  | zero => intro a ha; rfl
  | succ k ih =>
    intro a ha
    have hdiv : s * s ^ k ∣ s ^ d := by
      rw [← pow_succ']
      exact pow_dvd_pow s hk
    rw [layerValues, layerValues, coordinate_shift s (s ^ k) (s ^ d) q
      (layerValues s f k) (pow_pos hs _) (pow_pos hs _) hdiv a ha]
    apply coordinate_congr _ _ _ _ _ (pow_pos hs _)
    intro j hj
    exact ih (by omega) j (by omega)

def tableValues {s n : ℕ} (t : FiniteTable s ℕ n) (a : ℕ) : ℕ :=
  (FiniteTable.flatten t).getD a 0

theorem tableValues_code {s n : ℕ} (t : FiniteTable s ℕ n) (u : ClassVector s n) :
    tableValues t u.code.val = FiniteTable.lookup t u := by
  simp [tableValues, Vector.getD]

theorem tableValues_row {s n : ℕ} (t : FiniteTable s ℕ (n + 1)) (a : Fin s)
    (j : ℕ) (hj : j < s ^ n) :
    tableValues t (a.val * s ^ n + j) = tableValues t[a.val] j := by
  have hp : 0 < s ^ n := by omega
  have hindex : a.val * s ^ n + j < s ^ (n + 1) := by
    rw [pow_succ]
    have := a.isLt
    nlinarith
  have hdiv : (a.val * s ^ n + j) / s ^ n = a.val := by
    rw [Nat.mul_comm a.val (s ^ n), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (a.val * s ^ n + j) % s ^ n = j := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  have hindex' : a.val * s ^ n + j < s * s ^ n := by
    simpa [pow_succ, Nat.mul_comm] using hindex
  simp [tableValues, Vector.getD, FiniteTable.flatten,
    Vector.getElem?_eq_getElem hindex', Vector.getElem?_eq_getElem hj, hdiv, hmod]

theorem layers_congr (s k : ℕ) (f g : ℕ → ℕ) (hs : 0 < s) :
    ∀ a, (∀ j ≤ a, f j = g j) → layerValues s f k a = layerValues s g k a := by
  induction k with
  | zero => intro a h; exact h a le_rfl
  | succ k ih =>
    intro a h
    apply coordinate_congr _ _ _ _ _ (pow_pos hs _)
    intro j hj
    apply ih j
    intro q hq
    exact h q (by omega)

theorem full_layers_lookup {s n : ℕ} (hs : 0 < s) (t : FiniteTable s ℕ n)
    (u : ClassVector s n) :
    layerValues s (tableValues t) n u.code.val =
      FiniteTable.lookup (FiniteTable.sumAll t) u := by
  induction u with
  | nil => simp [layerValues, tableValues_code, FiniteTable.sumAll]
  | @cons n a u ih =>
    rw [layerValues, ClassVector.code]
    rw [coordinate_row s (s ^ n) (layerValues s (tableValues t) n) a.val u.code.val
      (pow_pos hs _) u.code.isLt a.isLt]
    rw [FiniteTable.sumAll, FiniteTable.lookup_sumFirst]
    rw [Finset.sum_range]
    have hsum :
        ∑ j : Fin (a.val + 1),
          layerValues s (tableValues t) n (j.val * s ^ n + u.code.val) =
        ∑ j : Fin (a.val + 1),
          FiniteTable.lookup (FiniteTable.sumAll (t[j.val]'(by have := j.isLt; have := a.isLt; omega))) u := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j.val < s := by have := j.isLt; have := a.isLt; omega
      rw [layers_shift s n j.val (tableValues t) hs n le_rfl u.code.val u.code.isLt]
      rw [layers_congr s n _ (tableValues t[j.val]) hs u.code.val
        (fun q hq => tableValues_row t ⟨j.val, hj'⟩ q (by omega))]
      exact ih t[j.val]
    rw [hsum]
    simp only [Vector.toList_map, List.map_take, List.map_map]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_ofFn, List.getElem_take, List.getElem_map, Vector.getElem_toList]
      rfl

theorem layers_lookup_suffix {s n : ℕ} (hs : 0 < s) (t : FiniteTable s ℕ n)
    (u : ClassVector s n) (k : ℕ) (hk : k ≤ n) :
    layerValues s (tableValues t) k u.code.val =
      FiniteTable.lookup (FiniteTable.suffixSums (n - k) t) u := by
  induction u with
  | nil =>
    have : k = 0 := by omega
    subst k
    simp [layerValues, FiniteTable.suffixSums, FiniteTable.sumAll, tableValues_code]
  | @cons n a u ih =>
    by_cases he : k = n + 1
    · subst k
      simpa [FiniteTable.suffixSums] using full_layers_lookup hs t (.cons a u)
    · have hkn : k ≤ n := by omega
      rw [ClassVector.code, layers_shift s n a.val (tableValues t) hs k hkn u.code.val u.code.isLt]
      rw [layers_congr s k _ (tableValues t[a.val]) hs u.code.val
        (fun q hq => tableValues_row t a q (by omega)), ih t[a.val] hkn]
      have hn : n + 1 - k = (n - k) + 1 := by omega
      rw [hn]
      simp [FiniteTable.suffixSums, FiniteTable.lookup]

end LinftySVP.Search.PrefixRuntimeScheduler
