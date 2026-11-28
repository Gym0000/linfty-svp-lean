import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedModel
import LinftySVP.Layered.Impl.ReduceBasis.TopModel
import LinftySVP.Layered.Proofs.C5.Cost

/-! Domains of the matrices at the actual C5 query sites. A query closes its
child log, so both the outer occurrences and each nested MV log are checked. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm C5 Preprocessing FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.rev_rank from LinftySVP.Layered.Proofs.C5.Slide

theorem admissible_of_rank {m d} (B : Mat m d) (pos : 0 < d) (rank : FullColRank B) :
    Admissible B := by
  refine ⟨pos, ?_, rank⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using rank.fintype_card_le_finrank

theorem profile_calls {α} {r : Run α} {o : Oracle} {k W}
    (profile : Profile r o k W) (q : Query) (occurs : q ∈ r.calls) : Admissible q.basis := by
  obtain ⟨pos,_,rank,_⟩ := profile.children q occurs
  exact admissible_of_rank _ pos rank

/-- The primal, reversed-dual and final-head query operands all use this block. -/
theorem move_input {m d} (B : Mat m d) (ad : Admissible B) (U : Change d)
    (unit : IsUnit U.det) {start len : ℕ} (pos : 0 < len) (inside : start+len ≤ d) (dual : Bool) :
    Admissible (SlideHistory.selected B U start len dual) := by
  have rank := block_rank _ (fullColRank_mul_intMatrix B ad.independent U unit) start len inside
  cases dual
  · exact admissible_of_rank _ pos rank
  · exact admissible_of_rank _ pos (C5.rev_rank _ rank)

theorem condition_input {m d} (B : Mat m d) (ad : Admissible B) (U : Change d)
    (unit : IsUnit U.det) {r : ℕ} (pos : 0 < r) (inside : r ≤ d) :
    Admissible (reverseDual (C5.block (applyChange B U) 0 r)) :=
  move_input B ad U unit pos (by simpa only [Nat.zero_add] using inside) true

theorem half_range {r : ℕ} (large : 4 ≤ r) :
    2 ≤ r-half r ∧ r-half r ≤ half r ∧ half r ≤ r := by unfold half; omega

theorem shortVia_calls (o : Oracle) {m d} (B : Mat m d) (ad : Admissible B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (exactUpTo : ExactUpTo o k)
    (q : Query) (occurs : q ∈ (shortVia o B k).calls) : Admissible q.basis := by
  obtain ⟨_,_,profile⟩ := shortVia_profile
  exact profile_calls (profile o B k ad.independent hq hk exactUpTo) q occurs

theorem short_head_input (o : Oracle) {m d} (B : Mat m d) (ad : Admissible B)
    (k : ℕ) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (exactUpTo : ExactUpTo o k) :
    Admissible (C5.block (applyChange B (slide o B k).out) 0 k) := by
  have unit := (slide_stopped o B ad.independent k hq hk exactUpTo).1
  exact move_input B ad _ unit (by omega) (by omega) false

theorem select_calls {m d} (B : Mat m d) (ad : Admissible B) (q : Query)
    (occurs : q ∈ (selectCoeff B).calls) : Admissible q.basis := by
  by_cases small : d < 64
  · rw [show selectCoeff B = query exactMV B from ite_eq_left small] at occurs
    obtain rfl := List.mem_singleton.mp occurs
    exact ad
  · obtain ⟨hq,hk,_⟩ := block_range (show 64 ≤ d by omega)
    rw [show selectCoeff B = shortVia exactMV B (blockLength d) from ite_eq_right small] at occurs
    exact shortVia_calls _ B ad _ hq hk (mv_exact _) q occurs

theorem round_suffix {n} (A : RationalBasis n) (valid : ValidInput A) (j : Fin n) :
    Admissible (Top.projectedBlock (C5.rounds A j.val).out j) := by
  have det := det_ne_zero_of_sameLattice (rounds_lattice A valid.2 j.val j.isLt.le) valid.2
  exact admissible_of_rank _ (by omega) (block_rank _ (Matrix.linearIndependent_cols_of_det_ne_zero det)
    j.val (n-j.val) (by omega))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
