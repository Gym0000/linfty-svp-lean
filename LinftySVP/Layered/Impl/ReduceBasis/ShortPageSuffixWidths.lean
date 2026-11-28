import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSlideWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageText

/-! Exact final-query coefficients and every matrix read by the five meters. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open FasterSVP.GDD26.A4Math
open C5.Widths
open private C5.leftCoordinates C5.coordinates_left C5.input_columns C5.coord_le_norm
  from LinftySVP.Layered.Proofs.C5.Cost

theorem exact_coeff_power {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    zwidth (exactMV B).out ≤ x^(e+40) := by
  let z := (exactMV B).out
  let Y : Mat m 1 := fun r _ => position B z r
  have radius := isShortest_norm_le_radius (mv_exact d B pos le_rfl rank) (col_mem_lattice B ⟨0,pos⟩)
    (rank.ne_zero _) (C5.input_columns B _ le_rfl _)
  have y := lattice_common B Y (fun _ => ⟨z,rfl⟩)
    (fun i _ => (C5.coord_le_norm (position B z) i).trans radius)
  have mat := (coordinates_common hx B hm hd wb).mul y
  have eq : (C5.leftCoordinates B).mulVec (position B z) = fun j => (z j : ℚ) := by
    unfold position
    rw [Matrix.mulVec_mulVec,C5.coordinates_left B rank,Matrix.one_mulVec]
  have each (i : Fin d) : (z i).natAbs.size+1 ≤ x^(e+36) := by
    have entry := mat.entry i 0
    have read : (C5.leftCoordinates B * Y) i 0 = (z i : ℚ) := congrFun eq i
    rw [read,Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at entry
    apply (show (z i).natAbs.size+1 ≤ 6*(x^(e+24)+(width B+2*width B)+m)+3 by omega).trans
    c5_matrix_bound hx
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  apply (Nat.add_le_add_left sum 1).trans
  c5_matrix_bound hx

theorem suffix_widths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let H := SlideShort.projected (@exactMV) B k
    width H ≤ (scale a)^578 ∧ zwidth (exactMV H).out ≤ (scale a)^618 ∧
      SlideShort.measure (@exactMV) B k ≤ (scale a)^630 := by
  intro B k H
  have hx := two a
  have hm := dimension a
  have hd := (Nat.sub_le a.n j.val).trans hm
  obtain ⟨hq,hk,kd⟩ := block_range large
  obtain ⟨unit,c,u⟩ := returned_widths reach j large
  have rank := fullColRank_mul_intMatrix B (projected_rank reach j) _ unit
  have h : width H ≤ (scale a)^578 :=
    block_power hx _ rank hm hd c 0 k (by omega)
  have z := exact_coeff_power hx H (block_rank _ rank 0 k (by omega)) (by omega) hm (kd.trans hd) h
  refine ⟨h,z,?_⟩
  change width B+width (applyChange B (slide (@exactMV) B k).out)+width H+
    width (intMatrixRat (slide (@exactMV) B k).out)+zwidth (exactMV H).out ≤ _
  exact C5.Widths.raise hx (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx (projected_power reach j) c) h) u) z) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
