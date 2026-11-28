import LinftySVP.Layered.Impl.ReduceBasis.PlacementsRelative
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords
import LinftySVP.Layered.Proofs.C5.WorkBits

/-! The selected logs below are sublists of the actual outer reduction log.
This lets the physical page proof use the explicit cwork bounds, including
the returned oracle work word, without introducing a new width hypothesis. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
open Algorithm Structured Kit ArrayKernel C5
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.projected_block from LinftySVP.Layered.Proofs.C5.Cost

theorem selected_query_in_round {n} (B : RationalBasis n) (j : Fin n) {q : Query}
    (occurs : q ∈ (selectCoeff (Top.projectedBlock B j)).calls) :
    q ∈ (oneRound B j).calls := by
  simp only [oneRound, C5.ArithmeticProof.matRead, C5.projected_block, Bind.bind,
    C5.arithmetic, Pure.pure, paid, List.nil_append, List.append_nil]
  exact List.mem_append_left _ occurs

theorem rounds_query_mono {n} (A : RationalBasis n) {i j : ℕ} (le : i ≤ j) {q : Query}
    (occurs : q ∈ (rounds A i).calls) : q ∈ (rounds A j).calls := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact occurs
  | succ j ih =>
    by_cases smaller : i ≤ j
    · change q ∈ (rounds A j).calls ++ _
      exact List.mem_append_left _ (ih smaller occurs)
    · obtain rfl : i = j+1 := by omega
      exact occurs

theorem selected_query_in_reduction {n} (A : RationalBasis n) (j : Fin n) {q : Query}
    (occurs : q ∈ (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).calls) :
    q ∈ (runReduction A).calls := by
  have next : q ∈ (rounds A (j.val+1)).calls := by
    simp only [rounds, Bind.bind, dite_eq_left j.isLt]
    exact List.mem_append_right _ (selected_query_in_round _ j occurs)
  exact List.mem_append_left _ (rounds_query_mono A (by omega : j.val+1 ≤ n) next)

theorem selected_work_le_reduction {n} (A : RationalBasis n) (j : Fin n) :
    (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).work ≤ (runReduction A).work := by
  have mono (i k : ℕ) (le : i ≤ k) : (rounds A i).work ≤ (rounds A k).work := by
    induction k generalizing i with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ k ih =>
      by_cases smaller : i ≤ k
      · rw [rounds, C5.Run.work_bind]
        exact (ih _ smaller).trans (Nat.le_add_right ..)
      · obtain rfl : i = k+1 := by omega
        exact le_rfl
  have round := Top.round_work (rounds A j.val).out j
  have next := (Top.rounds_next A j).2
  have last := Top.final_work A
  have later := mono (j.val+1) n (by omega)
  omega

/-- Work returned in register 218 by any actual selected query. -/
theorem query_work_std {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) {q : Query}
    (occurs : q ∈ (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).calls) :
    bits ((exactMV q.basis).work : ℤ) ≤ stdWidth a :=
  exact_call_work_bits reachable (selected_query_in_reduction A j occurs)

theorem selected_work_std {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) :
    bits ((selectCoeff (Top.projectedBlock (rounds A j.val).out j)).work : ℤ) ≤ stdWidth a :=
  (Nat.size_le_size (selected_work_le_reduction A j)).trans (reachable_work_bits reachable)

theorem short_work_std {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    bits ((shortVia (@exactMV) (Top.projectedBlock (rounds A j.val).out j)
      (blockLength (a.n-j.val))).work : ℤ) ≤ stdWidth a := by
  simpa only [selectCoeff, ite_eq_right (show ¬a.n-j.val < 64 by omega)] using selected_work_std reachable j

end LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
