import LinftySVP.Layered.Proofs.LeafMoments
import LinftySVP.Layered.Proofs.ListMoments

/-! Pointwise domination of the successful ordered lists of the capped tree. -/

noncomputable section

namespace LinftySVP.Layered.Main

open Algorithm Model LossProbability ResourceProbability LeafProposalBound Moments
open scoped Classical ENNReal

namespace CappedTree

open private ok_map_apply from LinftySVP.Layered.Proofs.ExtractionLoss
open private leafBox_aligned from LinftySVP.Layered.Proofs.LeafMoments
open private append_ok coin_atom extend fold_extend from LinftySVP.Layered.Proofs.ListMoments

private theorem pure_ok_atom {α : Type} (a b : α) :
    (PMF.pure (@Except.ok Stop α a)) (.ok b) = (PMF.pure a) b := by
  rw [← PMF.pure_map (@Except.ok Stop α) a, ok_map_apply]

/-- A stopped branch contributes zero to every successful output atom. -/
private theorem andThen_atom_le {α β : Type} {c : Comp (Answer α)} {p : PMF α}
    {f : α → Comp (Answer β)} {g : α → PMF β} (b : β)
    (hc : ∀ a, c.value (.ok a) ≤ p a)
    (hf : ∀ a, .ok a ∈ c.value.support → (f a).value (.ok b) ≤ g a b) :
    (andThen c f).value (.ok b) ≤ (p.bind g) b := by
  let G : Answer α → PMF β := fun
    | .error _ => PMF.pure b
    | .ok a => g a
  have he : (p.map (@Except.ok Stop α)).bind G = p.bind g := by
    rw [PMF.bind_map]
    rfl
  rw [andThen, Comp.value_bind, ← he, PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  rintro (e | a)
  · simp [Comp.value_pure, PMF.pure_apply]
  · rw [ok_map_apply]
    by_cases ha : .ok a ∈ c.value.support
    · exact mul_le_mul' (hc a) (hf a ha)
    · rw [(c.value.apply_eq_zero_iff _).mpr ha, zero_mul]
      exact zero_le

private theorem map_atom_le {α β : Type} {c : Comp (Answer α)} {p : PMF α}
    (f : α → β) (h : ∀ a, c.value (.ok a) ≤ p a) (b : β) :
    (mapC (fun r => r.map f) c).value (.ok b) ≤ (p.map f) b := by
  have he : mapC (fun r => r.map f) c = andThen c (fun a => Comp.pure (.ok (f a))) := by
    unfold mapC andThen
    apply congrArg c.bind
    funext r
    cases r <;> rfl
  rw [he]
  exact andThen_atom_le (g := fun a => PMF.pure (f a)) b h
    (fun a _ => by simp only [Comp.value_pure, pure_ok_atom, le_refl])

private theorem uniform_atom (m s : ℕ) (hm : 0 < m) (a : ℕ) :
    (uniform m s).value (.ok a) ≤ idealIndex m a := by
  have h := uniform_event_le m s hm {a}
  have he : okEvent ({a} : Set ℕ) = {.ok a} := by
    ext r
    cases r <;> simp
  rwa [he, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h

private theorem leaf_loop_atom {α : Type} (step : List α → Comp (Answer (List α)))
    (one : PMF (Option α))
    (step_atom : ∀ zs out, (step zs).value (.ok out) ≤
      ((one.map (fun o => zs.reverse ++ o.toList)).map List.reverse) out)
    (count : ℕ) (xs : List α) :
    let capped : ℕ → Comp (Answer (List α)) :=
      Nat.rec (costed 3 (.ok [])) (fun _ prev => andThen prev step)
    let reference : ℕ → PMF (List α) :=
      Nat.rec (PMF.pure []) (fun _ prev => prev.bind fun zs => one.map (fun o => zs ++ o.toList))
    (mapC (fun r => r.map List.reverse) (capped count)).value (.ok xs) ≤ reference count xs := by
  intro capped reference
  have loop_atom (t : ℕ) : ∀ out, (capped t).value (.ok out) ≤ ((reference t).map List.reverse) out := by
    induction t with
    | zero =>
      intro out
      have hc : capped 0 = costed 3 (.ok []) := rfl
      have hr : reference 0 = PMF.pure [] := rfl
      rw [hc, hr, costed_value, pure_ok_atom, PMF.pure_map, List.reverse_nil]
    | succ t ih =>
      intro out
      change (andThen (capped t) step).value (.ok out) ≤
        (((reference t).bind fun zs => one.map (fun o => zs ++ o.toList)).map List.reverse) out
      calc
        _ ≤ (((reference t).map List.reverse).bind fun zs =>
            (one.map (fun o => zs.reverse ++ o.toList)).map List.reverse) out :=
          andThen_atom_le out ih (fun zs _ => step_atom zs out)
        _ = _ := by simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, List.reverse_reverse]
  have h := map_atom_le List.reverse (loop_atom count) xs
  rwa [PMF.map_comp, show (List.reverse ∘ List.reverse : List α → List α) = id by
    funext zs; simp, PMF.map_id] at h

private theorem leaf_trial_atom {α : Type} (m s fee cap : ℕ) (hm : 0 < m) (point : ℕ → α)
    (inside : α → Prop) [DecidablePred inside] (retention : ℚ) (zs out : List α) :
    let actual := andThen (uniform m s) fun a =>
      Comp.pay fee <| if inside (point a) then
        andThen (bernoulli retention s) fun keep =>
          costed fee (if keep then appendBelow cap zs (point a) else .ok zs)
      else Comp.pure (.ok zs)
    let one := (idealIndex m).bind fun a =>
      if inside (point a) then
        (idealCoin retention).map (fun keep => if keep then some (point a) else none)
      else PMF.pure none
    actual.value (.ok out) ≤ ((one.map (fun o => zs.reverse ++ o.toList)).map List.reverse) out := by
  dsimp only
  rw [PMF.map_comp, PMF.map_bind]
  apply andThen_atom_le out (uniform_atom m s hm)
  intro a _
  rw [Comp.value_pay]
  by_cases hy : inside (point a)
  · simp only [ite_eq_left hy, PMF.map_comp]
    apply andThen_atom_le out (coin_atom _ _)
    intro keep _
    cases keep with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Function.comp_apply, Option.toList_none,
        List.append_nil, List.reverse_reverse, costed_value, pure_ok_atom, le_refl]
    | true =>
      simp only [ite_true, Function.comp_apply, Option.toList_some, ← List.reverse_cons,
        List.reverse_reverse]
      by_cases hfit : zs.length < cap
      · have he : appendBelow cap zs (point a) = .ok (point a :: zs) := by
          simp [appendBelow, guardList, hfit, Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [he, costed_value, pure_ok_atom]
      · simp [appendBelow, guardList, hfit, Bind.bind, Except.bind]
  · simp only [ite_eq_right hy, Comp.value_pure, PMF.pure_map, Function.comp_apply,
      Option.toList_none, List.append_nil, List.reverse_reverse, pure_ok_atom, le_refl]

private theorem leaf_range_pos {n : ℕ} {d : GridData n} (hd : Admissible d) :
    let R := rationalWidth n d.ell (treeDepth n)
    let b := ⌈(R + fmax n d.ell) / d.delta⌉
    0 < (2*b).toNat^n := by
  intro R b
  have hb : 0 < b := by
    obtain ⟨z, hz⟩ := leafBox_aligned hd
    change (R + fmax n d.ell) / d.delta = (z : ℚ) at hz
    have hEll := hd.1
    have hR : 0 < R := leaf_width_pos (n := n) hEll (treeDepth n)
    have hzpos : (0 : ℚ) < z :=
      hz ▸ div_pos (add_pos_of_pos_of_nonneg hR (by (unfold fmax fmaxWith; positivity))) hd.2.1
    simpa only [b, hz, Int.ceil_intCast] using (show 0 < z from by exact_mod_cast hzpos)
  exact pow_pos (Int.pos_iff_toNat_pos.mp (mul_pos (by decide) hb)) n

/-- The implementation keeps the successful leaf prefix in reverse order. -/
private theorem leaf_atom {n : ℕ} (S : ℕ) (d : GridData n) (hd : Admissible d)
    (c : Vec n) (xs : List (Vec n)) :
    (Model.leaf S d c).value (.ok xs) ≤ Model.idealLeaf d c xs := by
  let R := rationalWidth n d.ell (treeDepth n)
  dsimp only [Model.leaf, Model.idealLeaf]
  refine leaf_loop_atom (leafStep S d c) _ ?_ _ xs
  intro zs out
  rw [leafStep]
  exact leaf_trial_atom _ _ _ _ (leaf_range_pos hd) _ (· ∈ cube R) _ zs out

private theorem scan_atom {n : ℕ} (S : ℕ) (R r : ℚ) (ps : List (Vec n × Vec n))
    (left : ℕ) (zs out : List (Vec n)) :
    (mergeScan S R r ps left zs).value (.ok out) ≤ extend (q n) R r ps zs.reverse out := by
  induction ps generalizing left zs with
  | nil => rw [mergeScan, mergeScanWith, extend, costed_value, pure_ok_atom]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [mergeScan, mergeScanWith]
    cases guardWork left (overhead n S) with
    | error e => simp [PMF.pure_apply]
    | ok rest =>
      rw [Comp.value_pay, extend]
      by_cases hxy : eligible R r x y
      · rw [ite_eq_left hxy, ite_eq_left hxy]
        apply andThen_atom_le out (coin_atom _ _)
        intro keep _
        cases keep with
        | false => exact ih rest zs
        | true =>
          by_cases hfit : zs.length < Lcap n
          · have ha := append_ok zs (x-y) hfit
            change appendBelow (Lcap n) zs (x-y) = _ at ha
            simpa only [ite_true, ha, List.reverse_cons, mergeScan] using ih rest ((x-y)::zs)
          · simp [appendBelow, guardList, hfit, Bind.bind, Except.bind, Comp.value_pure,
              PMF.pure_apply]
      · rw [ite_eq_right hxy, ite_eq_right hxy]
        exact ih rest zs

private theorem merge_atom {n : ℕ} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys out : List (Vec n)) :
    (merge S d j xs ys).value (.ok out) ≤ idealMerge d j xs ys out := by
  let R := rationalWidth n d.ell (j+1)
  let r := rationalWidth n d.ell j
  let L := OccurrenceList.ofList xs
  let T := OccurrenceList.ofList ys
  let ps := (Search.InternalWork.candidatePairIds L T (ternary R)).map
    (fun (ij : L.ID × T.ID) => (L.value ij.1, T.value ij.2))
  have hi : idealMerge d j xs ys = extend (q n) R r ps [] := by
    rw [show extend (q n) R r ps [] = (PMF.pure []).bind (extend (q n) R r ps) by simp]
    rw [← fold_extend]
    simp only [idealMerge, ps, List.foldl_map, R, r, L, T]
  rw [hi]
  unfold merge reserved
  dsimp only
  split
  · simp [PMF.pure_apply]
  · rw [Comp.value_pay]
    exact scan_atom S R r ps _ [] out

end CappedTree

open CappedTree
open private reduce_mem_grid from LinftySVP.Layered.Proofs.MergeMoments

theorem cappedTree_holds : TreeComparison := by
  intro a d hd k
  induction k with
  | zero =>
    intro _ c _ xs
    rw [build, Comp.value_pay, idealBuild]
    exact leaf_atom a.S d hd c xs
  | succ k ih =>
    intro hk c hc out
    rw [build, Comp.value_pay, idealBuild]
    refine andThen_atom_le out (shift_atom d a.S) ?_
    intro z hz
    have hg := shift_grid hd.2.2.2.1 hz
    have hw := reduce_mem_grid hd.2.2.2.1 ⟨z-c, (Grid.grid a.n d.delta).sub_mem hg hc⟩
    refine andThen_atom_le out (ih (by omega) z hg) ?_
    intro xs _
    refine andThen_atom_le out (ih (by omega) _ hw) ?_
    intro ys _
    exact merge_atom a.S d _ xs ys out

end LinftySVP.Layered.Main
