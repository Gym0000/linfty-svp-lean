import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFuelV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- Before Pick.prepared the basic child itself calls LLL on its copied
query matrix. Its heap starts after that copy and its fuel uses the dual
of this occurrence, measured relative to the original conditioner input. -/
theorem small_basic_required {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    let r := d-j
    let D := visitDual B j
    let q := askWork (visitWork p B j) m r
    Kern3.requiredTop (BasicPreparation.scratch q m r) D ≤ reserveTop p B := by
  intro r D q
  let t := BasicPreparation.scratch q m r
  have room := reserve_small_frame p B ad hp hj
  change LLL.limit t m r+64*2^r*(m+r+2)^2 ≤ reserveTop p B at room
  have cache : LLL.cacheBase t m r ≤ LLL.limit t m r := Nat.le_add_right .. 
  have many : 1≤2^r := Nat.one_le_pow _ _ (by decide)
  have sq : 1≤(m+r+2)^2 := Nat.one_le_pow _ _ (by omega)
  have five : 5≤64*2^r*(m+r+2)^2 := by nlinarith [Nat.mul_le_mul many sq]
  have addr : Kern3.addressTop t m r ≤ reserveTop p B := max_le (by omega) (by omega)
  apply Kern3.requiredTop_of_fuel_bound D (visit_admissible B ad hj).independent addr
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hr : r≤x := by dsimp [r,x]; omega
  have word := reserve_dual_width B ad j
  change width D+2 ≤ x^16*(width B+2) at word
  apply le_trans _ (Nat.le_add_left (reserveCells m d (width B)) p)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity : 0<3^d))
  apply linearize (x := x) (k := 127) hx
  intro e wb
  have grow : width B+2 ≤ x^(e+3) :=
    (Nat.add_le_add_right wb 2).trans (show x^e+2 ≤ x^(e+3) by c5_matrix_bound hx)
  have wd : width D ≤ x^(e+19) := calc
    _ ≤ x^16*x^(e+3) := ((Nat.le_add_right _ 2).trans word).trans (Nat.mul_le_mul_left _ grow)
    _ = _ := by rw [←pow_add]; congr 1; omega
  change 4*(6*width D*r*r+2) ≤ x^(e+127)
  calc
    _ ≤ 4*(6*x^(e+19)*x*x+2) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
