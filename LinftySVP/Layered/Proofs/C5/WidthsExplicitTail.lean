import LinftySVP.Layered.Proofs.C5.WidthsExplicitInstall

/-! Numeric matrices on the path from primitive completion to the install
LLL call and its subsequent tidy pass, including the zero-column free tail. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open Impl.ReduceBasis
open private completion_entries matrix_entries_width input_columns reduced_columns columnBound_mono
  lll_same_gs from LinftySVP.Layered.Proofs.C5.Cost
open private ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic
open private completion_unit_all embed_unit combine_unit from LinftySVP.Layered.Proofs.C5.Slide

theorem coeff_word {d} (z : Coeff d) (i : Fin d) : bits (z i) ≤ zwidth z := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (z j).natAbs.size+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change (z i).natAbs.size ≤ 1+_
  omega

theorem completion_power {d x k} (hx : 2 ≤ x) (z : Coeff d) (pos : 0 < d)
    (hd : d ≤ x) (w : zwidth z ≤ x^k) : width (intMatrixRat (completion z)) ≤ x^(k+16) := by
  let s := zwidth z
  have limb (i : Fin d) : (z i).natAbs ≤ 2^s := (Nat.size_le.mp (coeff_word z i)).le
  have mag (i j : Fin d) : (completion z i j).natAbs ≤ 2^((s+1)*d) := by
    simpa only [pow_mul,pow_succ',mul_comm 2 (2^s)] using
      completion_entries z pos (Nat.one_le_two_pow) limb i j
  have word (i j : Fin d) : (encRat (intMatrixRat (completion z) i j)).length ≤ 2*((s+1)*d+2)+3 := by
    have b := Nat.size_le.mpr ((mag i j).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self ((s+1)*d))))
    change (encRat ((completion z i j : ℤ) : ℚ)).length ≤ _
    simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast]
    change 2*((completion z i j).natAbs.size+1)+3 ≤ _
    omega
  apply (matrix_entries_width hd _ hd word).trans
  dsimp only [s]
  c5_matrix_bound hx

theorem lll_output_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) :
    width (applyChange B (lll B).out) ≤ x^(k+58) ∧ width (intMatrixRat (lll B).out) ≤ x^(k+58) := by
  have gs := lll_same_gs B rank 1 (by simp) _ (input_columns B _ le_rfl)
  rw [ArithmeticProof.initial_basis] at gs
  have mag := reduced_columns _ (lll_stops B rank).2 _ gs
  have b : 2*width B+d+d+1 ≤ x^(k+10) := by c5_matrix_bound hx
  simpa only [Nat.max_eq_right (show k ≤ k+10 by omega),Nat.add_assoc] using
    change_power hx _ rank _ hm hd wb (columnBound_mono mag b)

def completed {m d} (B : Mat m d) := applyChange B (completion (selectCoeff B).out)
def installTail {m d} (B : Mat m d) := block (completed B) 1 (d-1)
def tidyChange {m d} (B : Mat m d) :=
  combine (completion (selectCoeff B).out) (embed 1 (lll (installTail B)).out)

theorem completed_rank {m d} (B : Mat m d) (h : FullColRank B) : FullColRank (completed B) :=
  fullColRank_mul_intMatrix B h _ (completion_unit_all _)

theorem tail_rank {m d} (B : Mat m d) (h : FullColRank B) (pos : 0 < d) : FullColRank (installTail B) :=
  block_rank _ (completed_rank B h) 1 _ (by omega)

theorem tidy_rank {m d} (B : Mat m d) (h : FullColRank B) (pos : 0 < d) :
    FullColRank (applyChange B (tidyChange B)) :=
  fullColRank_mul_intMatrix _ h _ (combine_unit (completion_unit_all _) (embed_unit 1 (by omega) _ (lll_unit _)))

structure InstallMatrices {m d} (a : Input) (B : Mat m d) : Prop where
  completion : width (intMatrixRat (C5.completion (selectCoeff B).out)) ≤ (scale a)^518
  completed : width (Widths.completed B) ≤ (scale a)^542
  tail : width (installTail B) ≤ (scale a)^590
  lllBasis : width (applyChange (installTail B) (lll (installTail B)).out) ≤ (scale a)^648
  lllChange : width (intMatrixRat (lll (installTail B)).out) ≤ (scale a)^648
  embedded : width (intMatrixRat (embed (d := d) 1 (lll (installTail B)).out)) ≤ (scale a)^666
  change : width (intMatrixRat (tidyChange B)) ≤ (scale a)^690
  tidy : width (applyChange B (tidyChange B)) ≤ (scale a)^714

private theorem product_right {m d r x i j} (hx : 2 ≤ x) (A : Mat m d) (B : Mat d r)
    (hm : m ≤ x) (hd : d ≤ x) (hr : r ≤ x) (wa : width A ≤ x^i) (wb : width B ≤ x^j)
    (ij : i ≤ j) : width (A*B) ≤ x^(j+24) := by
  simpa only [Nat.max_eq_right ij] using product_power hx A B hm hd hr wa wb

theorem install_matrices {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    InstallMatrices a (Top.projectedBlock (rounds A j.val).out j) := by
  let B := Top.projectedBlock (rounds A j.val).out j
  have hx := two a
  have hm := dimension a
  have hd := (Nat.sub_le a.n j.val).trans hm
  have pos : 0 < a.n-j.val := by omega
  have rank : FullColRank B := projected_rank h j
  have w : width B ≤ (scale a)^462 := projected_power h j
  have c := completion_power hx _ pos hd (select_power hx _ rank pos hm hd w)
  have b : width (completed B) ≤ (scale a)^542 := product_right (i := 462) (j := 518) hx _ _ hm hd hd w c (by decide)
  have t : width (installTail B) ≤ (scale a)^590 := block_power hx _ (completed_rank B rank) hm hd b 1 _ (by omega)
  have tailDim := (Nat.sub_le (a.n-j.val) 1).trans hd
  have out := lll_output_power hx _ (tail_rank B rank pos) hm tailDim t
  have em := embed_power hx 1 _ hd out.2
  have u : width (intMatrixRat (tidyChange B)) ≤ (scale a)^690 := by
    simpa only [tidyChange,combine,intMatrixRat,Matrix.map_mul] using product_right (i := 518) (j := 666) hx _ _ hd hd hd c em (by decide)
  exact ⟨c,b,t,out.1,out.2,em,u,product_right (i := 462) (j := 690) hx _ _ hm hd hd w u (by decide)⟩

end LinftySVP.Layered.Main.C5.Widths
