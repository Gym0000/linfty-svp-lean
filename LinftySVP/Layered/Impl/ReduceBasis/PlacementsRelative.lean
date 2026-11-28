import LinftySVP.Layered.Impl.ReduceBasis.SlideTopV2

/-! Relative reservations are required only for matrices that actually occur
in the selected query log. In particular, the large suffix itself is not
silently made into an additional exact-MV call. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
open Algorithm Structured Kit ArrayKernel C5

/-- The original request supplies the page and word allowance; the actual
query supplies its matrix. Both small direct calls and the queries made by
shortVia occur in this same selected log. No bound on budget.steps is needed. -/
def RelativeProvider (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n) (q : Query),
      q ∈ (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).calls →
      ∀ p : ℕ, 257 < p →
        (s.area p q.basis).hi ≤ p + page a.n a.S ∧
        (s.budget p q.basis).top ≤ p + page a.n a.S ∧
        (s.budget p q.basis).width ≤ stdWidth a + addressBits (p + page a.n a.S) + 2

theorem directPlacements_of_relative {s : SlideOracleV2.Interface (@exactMV)}
    (relative : RelativeProvider s) : SlideTopV2.DirectPlacements s := by
  intro a A reachable j small p high
  let B := Top.projectedBlock (rounds A j.val).out j
  let q : Query := ⟨a.n, a.n-j.val, B, (exactMV B).out, (exactMV B).work⟩
  have occurs : q ∈ (selectCoeff B).calls := by
    rw [show selectCoeff B = query (@exactMV) B from ite_eq_left small]
    exact List.mem_singleton_self q
  exact relative a A reachable j q occurs p high

/-- Specialization to the queries of the actual large-suffix execution. -/
theorem short_queries_relative {s : SlideOracleV2.Interface (@exactMV)}
    (relative : RelativeProvider s) {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (q : Query)
    (occurs : q ∈ (shortVia (@exactMV) (Top.projectedBlock (rounds A j.val).out j)
      (blockLength (a.n-j.val))).calls) (p : ℕ) (high : 257 < p) :
    SlideTopV2.RelativeCall s a p q.basis := by
  apply relative a A reachable j q _ p high
  rwa [show selectCoeff (Top.projectedBlock (rounds A j.val).out j) =
    shortVia (@exactMV) (Top.projectedBlock (rounds A j.val).out j)
      (blockLength (a.n-j.val)) from ite_eq_right (by omega)]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
