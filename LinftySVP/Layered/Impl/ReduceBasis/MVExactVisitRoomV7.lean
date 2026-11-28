import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFirstFeeV6
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Dual

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open private numerical_slice from LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveKernels

theorem visitKernelRoom {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) {q : ℕ} (site : q=visitWork p B j ∨ q=visitNode p B (j+1))
    {a b c : ℕ} (ha : a≤ m+d) (hb : b≤ m+d) (hc : c≤ m+d) :
    LLL.limit q a b < reserveTop p B ∧ SlideBlock.limit q a b c < reserveTop p B ∧
    SlideInstall.ceiling (SlideInstall.bufferStart (q+96) a b) a b < reserveTop p B := by
  obtain ⟨addr,bl,inst⟩ := numerical_slice q (width B) ha hb hc
  have ll := Kern3.limit_le addr
  have seven := reserve_slice_seven m d (width B)
  rcases site with rfl|rfl
  · have outer := reserve_visit_work_room p B ad hp hj
    omega
  · have outer := reserve_frontier_room p B ad hp (j := j+1) (by omega)
    omega

theorem visitWordRoom {m d p j W k} {B : Mat m d} {w : Window} (ad : SlideOracleV2.Admissible B)
    (hj : j<d) (fit : (reserveStar.budget p B).fits w) (hk : k≤ m+d)
    (one : 1≤W) (sm : W≤visitOperandBits B j) : Kern.Widths k W (w.env 0).width := by
  have bound := reserve_visit_operands B ad hj
  have wr := fit.2
  change reserveWords m d (width B)+_+2 ≤ _ at wr
  have le := Nat.mul_le_mul (show k+1≤ m+d+2 by omega) (show 4*W+4≤4*visitOperandBits B j+4 by omega)
  have dot := Nat.mul_le_mul_left k (show 2*W+1≤4*W+4 by omega)
  rw [Nat.add_mul,Nat.one_mul] at le
  exact ⟨one,by omega,by omega,by omega,by omega⟩

/-- A Gram or dual pass on a projected prefix fits the linear reservation. -/
theorem visitPassRoom {m d p j} {B : Mat m d} {w : Window} (ad : SlideOracleV2.Admissible B)
    (fit : (reserveStar.budget p B).fits w) :
    let C := applyChange B (conditionPrefix B j).out
    let P := C5.block C 0 (d-j)
    Kern4.passWords m (d-j) (width P) ≤ (w.env 0).width := by
  intro C P
  let x := m+d+2
  have cap : width P+2≤x^16*(width B+2) :=
    (Nat.add_le_add_right (reserve_leading_width C (Nat.sub_le ..)) 2).trans (reserve_prefix_width B ad j)
  have num : 20485≤x^15 := (show 20485 ≤ 2^15 by decide).trans (Nat.pow_le_pow_left (by (dsimp only [x]; omega)) 15)
  have fitW := fit.2
  change reserveWords m d (width B)+_+2≤_ at fitW
  apply le_trans _ (show reserveWords m d (width B)≤_ by omega)
  calc
    Kern4.passWords m (d-j) (width P) ≤ (x^15*x^3)*(x^16*(width B+2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul num (Nat.pow_le_pow_left (by (dsimp only [x]; omega)) 3)) cap
    _ = x^34*(width B+2) := by rw [← Nat.mul_assoc,← pow_add,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 34≤304))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
