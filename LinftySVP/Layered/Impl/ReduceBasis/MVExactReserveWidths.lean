import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserve
import LinftySVP.Layered.Proofs.C5.WidthsExplicitCondition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideGramSize FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.Widths.prefix_bound from LinftySVP.Layered.Proofs.C5.WidthsExplicitCondition
open private C5.col_entry_abs C5.matrix_entries_width C5.leftCoordinates C5.coordinates_left
  from LinftySVP.Layered.Proofs.C5.Cost
open private C5.block_zero C5.leading from LinftySVP.Layered.Proofs.C5.Slide

private def prefixBits (d W : ℕ) := W+(2*W+d+d+1+d*(2*d+1))

/-- A joint denominator and magnitude estimate measured at the original
input, uniformly in the number of committed changes. -/
private theorem prefixCommon {m d} (B : Mat m d) (rank : FullColRank B) (j : ℕ) :
    Common (applyChange B (conditionPrefix B j).out) (prefixBits d (width B)) := by
  exact C5.Widths.lattice_common B _ (fun c => lattice_mul_intMatrix_subset B ((conditionPrefix B j).out) (col_mem_lattice _ c))
    (fun i c => (C5.col_entry_abs _ i c).trans (((C5.Widths.prefix_bound B rank j).2) c))

private theorem encoded_le {m d x k} {B : Mat m d} (hm : m ≤ x) (hd : d ≤ x) (h : Common B k) :
    width B + 2 ≤ 2*x+1+2*(2*x+1)+x*x*(6*k+3)+2 :=
  Nat.add_le_add_right (C5.matrix_entries_width hd B hm h.entry) 2

private theorem transformed_arith {x W m d r : ℕ} (hx : 2 ≤ x) (hm : m ≤ x) (hd : d ≤ x) (hr : r ≤ x) :
    let k := prefixBits d W
    let wide := k + inverseWidth r (k+k+m) + r
    2*x+1+2*(2*x+1)+x*x*(6*wide+3)+2 ≤ x^16*(W+2) := by
  dsimp only [prefixBits,inverseWidth]
  let t := prefixBits x W
  calc
    _ ≤ 2*x+1+2*(2*x+1)+x*x*(6*(t+inverseWidth x (t+t+x)+x)+3)+2 := by
      dsimp [t,prefixBits,inverseWidth]; gcongr
    _ ≤ _ := by
      dsimp [t,prefixBits,inverseWidth]
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
      ring_nf
      omega

theorem reserve_prefix_width {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (j : ℕ) :
    width (applyChange B (conditionPrefix B j).out) + 2 ≤ (m+d+2)^16*(width B+2) := by
  let x := m+d+2
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  apply (encoded_le hm hd (prefixCommon B ad.independent j)).trans
  apply le_trans _ (transformed_arith (W := width B) (by dsimp [x]; omega) hm hd hd)
  gcongr
  omega

/-- The leading block is a column restriction. Reverse dualization uses
one inverse Gram matrix over that same common denominator. -/
theorem reserve_dual_width {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (j : ℕ) :
    width (visitDual B j) + 2 ≤ (m+d+2)^16*(width B+2) := by
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let r := d-j
  let P := C5.block C 0 r
  have sub : r≤d := Nat.sub_le .. 
  have rank := fullColRank_mul_intMatrix B ad.independent U (C5.Widths.prefix_bound B ad.independent j).1
  have selected : Common P (prefixBits d (width B)) := by
    rw [show P=C5.leading C r sub from C5.block_zero C sub]
    exact (prefixCommon B ad.independent j).select id (Fin.castLE sub)
  have gram := selected.mul (selected.transpose.mul selected).inv
  rw [←dual_formula P (block_rank C rank 0 r (by omega))] at gram
  have rev := gram.select id Fin.rev
  have eq : visitDual B j=(C5.dual P).submatrix id Fin.rev := by
    ext i k; simp [visitDual,P,C,U,r,reverseDual,tabulate_eq]
  rw [eq]
  exact (encoded_le (by omega) (sub.trans (by omega)) rev).trans (transformed_arith (by omega) (by omega) (by omega) (sub.trans (by omega)))

theorem reserve_short_words {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (j : ℕ) :
    shortWords m (d-j) (width (visitDual B j)) ≤ reserveWords m d (width B) := by
  let x := m+d+2
  calc
    _ ≤ x^256*(x^16*(width B+2)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by (dsimp [x]; omega)) _) (reserve_dual_width B ad j)
    _ = x^(256+16)*(width B+2) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ x^304*(width B+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [x]; omega) (by decide))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
