import LinftySVP.Layered.Proofs.ResourceProbability
import LinftySVP.Search.TerminalReports

/-! Work reservations count queried occurrence pairs and the actual group
setups. A guard rejection requires the full reservation to exceed its cap. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model LossProbability StopProbability ResourceProbability Moments
open Search.Terminal (TaggedID leftIds rightIds groupReports labelGroups)
open scoped Classical ENNReal BigOperators

namespace WorkLoss

private def units (n : ℕ) := 3^n * 2^(8*h n)

private theorem units_pos (n : ℕ) : 0 < units n := by unfold units; positivity

private theorem guard_ok {left fee : ℕ} (h : fee ≤ left) :
    guardWork left fee = .ok (left-fee) := by rw [guardWork_def, ite_eq_left h]

private theorem scan_avoids {n : ℕ} (S : ℕ) (R r : ℚ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (xs : List (Vec n))
    (h : ps.length * overhead n S ≤ left) :
    avoids (mergeScan S R r ps left xs) .work := by
  induction ps generalizing left xs with
  | nil => exact avoids_costed _ (by simp)
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    let fee := overhead n S
    have h' : ps.length*fee + fee ≤ left := by simpa only [List.length_cons, Nat.add_mul, one_mul] using h
    have hrest : ps.length*fee ≤ left-fee := by omega
    rw [mergeScan, mergeScanWith, guard_ok (by omega)]
    apply avoids_pay
    split
    · apply avoids_andThen (bernoulli_avoids _ _ (by decide))
      intro keep _
      cases ha : (if keep then appendBelow (Lcap n) xs (x-y) else .ok xs) with
      | error e =>
        apply avoids_pure
        intro he
        have hw := ha.trans he
        split at hw
        · exact append_ne_error _ _ _ (by decide) hw
        · cases hw
      | ok ys => exact ih _ _ hrest
    · exact ih _ _ hrest

private def mergeUnits {n : ℕ} (R : ℚ) (xs ys : List (Vec n)) : ℕ :=
  3^n + xs.length + ys.length + 1 +
    (Search.InternalWork.candidatePairIds (OccurrenceList.ofList xs) (OccurrenceList.ofList ys) (ternary R)).length

private theorem merge_safe {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n))
    (h : mergeUnits (rationalWidth n d.ell (j+1)) xs ys ≤ units n) :
    avoids (merge S d j xs ys) .work := by
  let R := rationalWidth n d.ell (j+1)
  let L := OccurrenceList.ofList xs
  let T := OccurrenceList.ofList ys
  let u := 3^n+xs.length+ys.length+1
  let ids := Search.InternalWork.candidatePairIds L T (ternary R)
  let fee := overhead n S
  have h₀ : u*fee + ids.length*fee ≤ Wcap n S := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  have h₁ : u*fee ≤ Wcap n S := by omega
  have h₂ : ids.length*fee ≤ Wcap n S-u*fee := by omega
  unfold merge reserved
  dsimp only
  rw [guard_ok h₁]
  apply avoids_pay
  exact scan_avoids _ _ _ _ _ _ (by simpa only [List.length_map] using h₂)

private theorem mean_cost_bound {α : Type} (p : PMF α) (E : Set α)
    (u cap : ℕ) (hcap : 0 < cap) (h : u ≤ cap → p.toOuterMeasure E = 0) :
    p.toOuterMeasure E ≤ (u : ℝ≥0∞) * (cap : ℝ≥0∞)⁻¹ := by
  by_cases hc : u ≤ cap
  · rw [h hc]
    exact zero_le
  · refine (measure_le_one _ _).trans ?_
    have hE : (cap : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcap.ne'
    have hcap' := ENNReal.mul_inv_cancel hE (by simp)
    rw [← hcap']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show cap ≤ u by omega)) (zero_le)

private theorem merge_risk {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) :
    risk (merge S d j xs ys) .work ≤
      (mergeUnits (rationalWidth n d.ell (j+1)) xs ys : ℝ≥0∞) * (units n : ℝ≥0∞)⁻¹ :=
  mean_cost_bound _ _ _ _ (units_pos n) (fun h => risk_eq_zero (merge_safe S d j xs ys h))

private theorem terminalScan_safe {n : ℕ} {B : RationalBasis n} (fee : ℕ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (b : Candidate B) (h : ps.length*fee ≤ left) :
    ∀ out ∈ (terminalScan fee ps left b).value.support, out.stop = none := by
  induction ps generalizing left b with
  | nil => simp [terminalScan]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have h' : ps.length*fee + fee ≤ left := by simpa only [List.length_cons,Nat.add_mul,one_mul] using h
    rw [terminalScan, guard_ok (show fee ≤ left by omega), Comp.value_pay]
    exact ih (left-fee) (update b (x-y)) (by omega)

private def setupUnits (n H : ℕ) {α β : Type} (g : Search.Terminal.Group (α ⊕ β)) : ℕ :=
  let l := (leftIds g).length
  let r := (rightIds g).length
  if l+r ≤ H then 1+l*r else 1+2^n+l+r

private def terminalStep {n : ℕ} {B : RationalBasis n} (L R : OccurrenceList (Vec n))
    (ell : ℚ) (fee : ℕ) (acc : Comp (SearchResult B × ℕ)) (g : Search.Terminal.Group (TaggedID L R)) :
    Comp (SearchResult B × ℕ) :=
  acc.bind fun (v,left) =>
    if v.stop.isSome then Comp.pure (v,left) else
    let setup := setupUnits n (Search.Terminal.threshold n) g * fee
    match guardWork left setup with
    | .error e => costed 3 (⟨v.best,some e⟩,0)
    | .ok rem =>
      let ps := groupReports L R (inside ell) (Search.Terminal.threshold n) g
      let vals := ps.map (fun ij => (L.value ij.1,R.value ij.2))
      Comp.pay setup (mapC (fun out => (out,rem-ps.length*fee))
        (terminalScan fee vals rem v.best))

private def groupUnits {n : ℕ} (L R : OccurrenceList (Vec n)) (ell : ℚ) (g : Search.Terminal.Group (TaggedID L R)) :=
  setupUnits n (Search.Terminal.threshold n) g +
    (groupReports L R (inside ell) (Search.Terminal.threshold n) g).length

private theorem fold_terminal_safe {n : ℕ} {B : RationalBasis n} (L R : OccurrenceList (Vec n))
    (ell : ℚ) (fee : ℕ) (gs : List (Search.Terminal.Group (TaggedID L R))) (acc : Comp (SearchResult B × ℕ))
    (h : ∀ st ∈ acc.value.support, st.1.stop = none ∧ ((gs.map (groupUnits L R ell)).sum)*fee ≤ st.2) :
    ∀ st ∈ (gs.foldl (terminalStep L R ell fee) acc).value.support, st.1.stop = none := by
  induction gs generalizing acc with
  | nil => exact fun st hs => (h st hs).1
  | cons g gs ih =>
    apply ih
    intro st hs
    rw [terminalStep, Comp.value_bind] at hs
    obtain ⟨⟨v,left⟩,hv,hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
    obtain ⟨hv',hle⟩ := h (v,left) hv
    dsimp only at hv' hle hs
    let s := setupUnits n (Search.Terminal.threshold n) g
    let ps := groupReports L R (inside ell) (Search.Terminal.threshold n) g
    let rest := ((gs.map (groupUnits L R ell)).sum)
    have hsum : s*fee + ps.length*fee + rest*fee ≤ left := by
      simpa only [List.map_cons, List.sum_cons, groupUnits, Nat.add_mul, s, ps, rest] using hle
    rw [ite_eq_right (by simp [hv'])] at hs
    rw [guard_ok (show s*fee ≤ left by omega), Comp.value_pay, value_mapC] at hs
    obtain ⟨out,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    refine ⟨terminalScan_safe _ _ _ _ ?_ out ho, ?_⟩
    · rw [List.length_map]
      change ps.length*fee ≤ left-s*fee
      omega
    · change rest*fee ≤ left-s*fee-ps.length*fee
      omega

private theorem group_setup_le {n : ℕ} {α β : Type} (g : Search.Terminal.Group (α ⊕ β))
    (h : g.members ≠ []) :
    setupUnits n (Search.Terminal.threshold n) g ≤
      (Search.Terminal.threshold n + 2)*g.members.length := by
  let H := Search.Terminal.threshold n
  have hsize := Search.Terminal.leftIds_length_add_rightIds g
  have hp : 1 ≤ g.members.length := List.length_pos_iff.mpr h
  unfold setupUnits
  dsimp only
  split
  · have hs := Search.Terminal.smallGroup_pairs H (leftIds g).length (rightIds g).length (by assumption)
    rw [hsize] at hs
    nlinarith
  · have hs := Search.Terminal.heavy_table_charge (2^n) H g.members.length
      (Search.Terminal.threshold_square n) (by omega)
    nlinarith

private theorem sum_groups_le {n : ℕ} (L R : OccurrenceList (Vec n)) (ell : ℚ) (lab : Vec n → ℕ) :
    ((labelGroups L R lab).map (groupUnits L R ell)).sum ≤
      (Search.Terminal.threshold n+2)*(L.length+R.length) +
        (Search.Terminal.reports L R lab (inside ell) (Search.Terminal.threshold n)).length := by
  let H := Search.Terminal.threshold n
  let gs := labelGroups L R lab
  have hnon : ∀ g ∈ gs, g.members ≠ [] := by
    unfold gs labelGroups Search.Terminal.groups
    exact Search.Terminal.runs_nonempty _ _
  have hfold (ls : List (Search.Terminal.Group (TaggedID L R))) (hn : ∀ g ∈ ls, g.members ≠ []) :
      (ls.map (groupUnits L R ell)).sum ≤
        (H+2)*(ls.map (fun g => g.members.length)).sum +
          (ls.flatMap (groupReports L R (inside ell) H)).length := by
    induction ls with
    | nil => simp
    | cons g ls ih =>
      have hg : setupUnits n (Search.Terminal.threshold n) g ≤ (H+2)*g.members.length :=
        group_setup_le (n := n) g (hn _ (by simp))
      have ht := ih (fun g hg => hn g (List.mem_cons_of_mem _ hg))
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,groupUnits,Nat.mul_add]
      dsimp only [H] at ht hg ⊢
      omega
  simpa only [gs, H, Search.Terminal.labelGroups_total_size, Search.Terminal.reports] using hfold gs hnon

private def terminalUnits {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) : ℕ :=
  1 + (Search.Terminal.threshold n+3)*(xs.length+ys.length) +
    (Search.Terminal.reports (OccurrenceList.ofList xs) (OccurrenceList.ofList ys)
      (label B d.gamma z) (inside d.ell) (Search.Terminal.threshold n)).length

private theorem terminal_safe {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) (h : terminalUnits (B := B) d z xs ys ≤ units n) :
    ∀ out ∈ (terminal d z xs ys b).value.support, out.stop = none := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let gs := labelGroups L R (label B d.gamma z)
  let fee := overhead n (inputSize B)
  let start := (1+xs.length+ys.length)*fee
  let cap := Wcap n (inputSize B)
  have hsum := sum_groups_le L R d.ell (label B d.gamma z)
  have heb : (1+xs.length+ys.length) + (gs.map (groupUnits L R d.ell)).sum ≤ units n := by
    have h' : (gs.map (groupUnits L R d.ell)).sum ≤
        (Search.Terminal.threshold n+2)*(xs.length+ys.length) +
          (Search.Terminal.reports L R (label B d.gamma z) (inside d.ell) (Search.Terminal.threshold n)).length := hsum
    change 1 + (Search.Terminal.threshold n+3)*(xs.length+ys.length) +
      (Search.Terminal.reports L R (label B d.gamma z) (inside d.ell) (Search.Terminal.threshold n)).length ≤ units n at h
    rw [show Search.Terminal.threshold n+3 = (Search.Terminal.threshold n+2)+1 by omega, Nat.add_mul, one_mul] at h
    omega
  have hm := Nat.mul_le_mul_right fee heb
  rw [Nat.add_mul] at hm
  change start + (gs.map (groupUnits L R d.ell)).sum*fee ≤ cap at hm
  have hcap : start ≤ cap := by omega
  intro out ho
  unfold terminal terminalWith at ho
  dsimp only at ho
  rw [guard_ok hcap, Comp.value_pay, value_mapC] at ho
  obtain ⟨st,hst,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  apply fold_terminal_safe L R d.ell fee gs (Comp.pure (⟨b,none⟩,cap-start)) ?_ st hst
  intro t ht
  simp only [Comp.value_pure, PMF.mem_support_pure_iff] at ht
  subst t
  exact ⟨rfl,(by omega)⟩

private theorem terminal_risk {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) :
    (terminal d z xs ys b).value.toOuterMeasure {out | out.stop = some .work} ≤
      (terminalUnits (B := B) d z xs ys : ℝ≥0∞) * (units n : ℝ≥0∞)⁻¹ :=
  mean_cost_bound _ _ _ _ (units_pos n) (fun h => measure_eq_zero (fun out ho he => by
    change out.stop = some .work at he
    simp [terminal_safe d z xs ys b h out ho] at he))

end WorkLoss
end LinftySVP.Layered.Main
