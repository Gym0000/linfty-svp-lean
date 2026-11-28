import LinftySVP.Layered.Impl.ReduceBasis.ShortPageChildren
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAsk

/-! Query preparation, copyback and durable commit for every actual nested
oracle matrix, using the same certified code and the original parent page. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk

private theorem fee_word {a : Input} (n : ℕ) (sum : n ≤ (C5.Widths.scale a)^659) :
    (arithmeticFee n).size ≤ stdWidth a := by
  have fee : arithmeticFee n ≤ 2^(6+(n+2)*8) := by
    calc
      _ ≤ 2^6*(2^(n+2))^8 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [pow_add 2 6 ((n+2)*8),pow_mul 2 (n+2) 8]
  have b := Nat.size_le_size fee
  rw [Nat.size_pow] at b
  exact b.trans (C5.Widths.std (k := 675) (by c5_matrix_bound (C5.Widths.two a)) (by decide))

private theorem work_add {u v W : ℕ} (hu : u.size ≤ W) (hv : v.size ≤ W) : (u+v).size ≤ W+1 := by
  apply Nat.size_le.mpr
  have a := Nat.size_le.mp hu
  have b := Nat.size_le.mp hv
  rw [pow_succ]; omega

private theorem call_word_from_basis {m d} (a : Input) (H : Mat m d)
    (ad : SlideOracleV2.Admissible H) (hm : m ≤ C5.Widths.scale a) (hd : d ≤ C5.Widths.scale a)
    (bw : width H ≤ (C5.Widths.scale a)^618) (ops : (exactMV H).work.size ≤ stdWidth a) :
    width H ≤ stdWidth a ∧ zwidth (exactMV H).out ≤ stdWidth a ∧ (query (@exactMV) H).work.size ≤ stdWidth a+1 := by
  have hx := C5.Widths.two a
  have zw := exact_coeff_power (e := 618) hx H ad.independent ad.positive hm hd bw
  have width := work_add (u := arithmeticFee (width H+zwidth (exactMV H).out))
    (v := (exactMV H).work) (W := stdWidth a) (fee_word (a := a) (width H+zwidth (exactMV H).out) (C5.Widths.add (i := 618) (j := 658) hx bw zw)) ops
  have eq := congrArg Nat.size (SlideOracle.query_fields (@exactMV) H).2.2.1
  exact ⟨C5.Widths.std (a := a) bw (by decide),C5.Widths.std (a := a) zw (by decide),eq.le.trans width⟩

theorem selected_call_words {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    ∀ Q ∈ (shortVia (@exactMV) B k).calls,
      width Q.basis ≤ stdWidth a ∧ zwidth (exactMV Q.basis).out ≤ stdWidth a ∧
      (query (@exactMV) Q.basis).work.size ≤ stdWidth a+1 := by
  intro B k Q hit
  obtain ⟨hq,hk,_⟩ := block_range large
  have dom := SlideOracleV2.shortVia_calls (@exactMV) B (SlideOracleV2.round_suffix A reach.1.1 j) k hq hk (mv_exact _) Q hit
  obtain ⟨rows,d,bw,_⟩ := all_query_widths reach j large Q hit
  have occurs : Q ∈ (selectCoeff B).calls := by
    rw [show selectCoeff B=shortVia (@exactMV) B k from ite_eq_right (show ¬a.n-j.val < 64 by omega)]
    exact hit
  exact call_word_from_basis a Q.basis dom (rows ▸ C5.Widths.dimension a) (d.trans (C5.Widths.dimension a)) bw
    (Placements.query_work_std reach j occurs)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
