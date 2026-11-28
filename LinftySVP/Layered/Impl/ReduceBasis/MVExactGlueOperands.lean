import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCounters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths ShortPage Preprocessing FasterSVP.GDD26
open FasterSVP.GDD26.A4Math
open private C5.input_columns C5.leftCoordinates C5.coordinates_left C5.coord_le_norm from LinftySVP.Layered.Proofs.C5.Cost
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

private theorem preparedCoeffPower {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    zwidth (svpPrepared B).out ≤ x^(e+40) := by
  let z := (svpPrepared B).out
  let Y : Mat m 1 := fun r _ => position B z r
  have radius := isShortest_norm_le_radius (C5.prepared_shortest B rank pos) (col_mem_lattice B ⟨0,pos⟩)
    (rank.ne_zero _) (C5.input_columns B _ le_rfl _)
  have y := lattice_common B Y (fun _ => ⟨z,rfl⟩)
    (fun i _ => (C5.coord_le_norm (position B z) i).trans radius)
  have eq : (C5.leftCoordinates B).mulVec (position B z) = fun j => (z j : ℚ) := by
    unfold position
    rw [Matrix.mulVec_mulVec,C5.coordinates_left B rank,Matrix.one_mulVec]
  have each (i : Fin d) : (z i).natAbs.size+1 ≤ x^(e+36) := by
    have entry := ((coordinates_common hx B hm hd wb).mul y).entry i 0
    have read : (C5.leftCoordinates B * Y) i 0 = (z i : ℚ) := congrFun eq i
    rw [read,Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at entry
    apply (show (z i).natAbs.size+1 ≤ 6*(x^(e+24)+(width B+2*width B)+m)+3 by omega).trans
    c5_matrix_bound hx
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  apply (Nat.add_le_add_left sum 1).trans
  c5_matrix_bound hx

theorem glueOperandWidths {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) :
    let s := conditioner B
    let C := applyChange B s.out
    let z := (svpPrepared C).out
    let U := width (intMatrixRat s.out)
    let W := width B+U
    1+d*(2*W+1)+width C+width B+U+zwidth z+d+2 ≤ reserveWords m d (width B) := by
  intro s C z U W
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  have rank := fullColRank_mul_intMatrix B ad.independent s.out (conditioner_unit B ad.independent)
  apply linearize (x := x) (k := 303) hx
  intro e wb
  obtain ⟨_,cw,uw⟩ := prefix_power hx B ad.independent hm hd wb d
  have c : width C ≤ x^(e+60) := cw
  have u : U ≤ x^(e+60) := uw
  have zbound : zwidth z ≤ x^(e+60+40) := preparedCoeffPower hx C rank ad.positive hm hd c
  dsimp only [W]
  calc
    _ ≤ 1+d*(2*(x^e+x^(e+60))+1)+x^(e+60)+x^e+x^(e+60)+x^(e+60+40)+d+2 := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
