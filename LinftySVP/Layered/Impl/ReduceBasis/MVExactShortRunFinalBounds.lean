import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunInner
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths ShortPage SlideShort Preprocessing FasterSVP.GDD26
open private basicCoeffPower linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

private theorem changePower {m d x e} (hx : 2≤x) (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (hm : m≤x) (hd : d≤x) (wd : width D ≤ x^e) :
    let U := (slide (@basicMV) D (half d)).out
    IsUnit U.det ∧ width (applyChange D U) ≤ x^(e+68) ∧ width (intMatrixRat U) ≤ x^(e+68) := by
  intro U
  have st := shortFinalState D large ad
  exact ⟨st.1,shortStatePowers hx D ad U st hm hd wd⟩

/-- One bound for the five meters, rational dot products, Gram residuals,
and the signed integer partial sums in the final multiplication. -/
theorem short_final_words {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D) :
    let k := half d
    let U := (slide (@basicMV) D k).out
    let C := transformed (@basicMV) D k
    let H := projected (@basicMV) D k
    let z := (basicMV H).out
    let A := width D+width (intMatrixRat U)
    let G := gramData C
    measure (@basicMV) D k + (width (intMatrixRat U)+zwidth z+d) + (1+d*(2*A+1)) +
      (1+m*(2*G+1)+(3*G+2)+(2*G+1)+G) ≤ shortWords m d (width D) := by
  intro k U C H z A G
  let x := m+d+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have hd : d ≤ x := by dsimp [x]; omega
  have kd : k ≤ d := (SlideOracleV2.half_range large).2.2
  apply le_trans _ (Nat.mul_le_mul_right (width D+2)
    (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 221≤256)))
  apply linearize (k := 220) hx
  intro e wd
  obtain ⟨unit,wc,wu⟩ := changePower hx D large ad hm hd wd
  change width C ≤ x^(e+68) at wc
  have full : FullColRank C := fullColRank_mul_intMatrix D ad.independent U unit
  have wh : width H ≤ x^(e+116) := block_power hx C full hm hd wc 0 k (by omega)
  have kp : 0<k := by dsimp only [k,half]; omega
  have wz : zwidth z ≤ x^(e+156) := basicCoeffPower hx H (block_rank C full 0 k (by omega)) kp hm (kd.trans hd) wh
  have wg : G ≤ x^(e+108) := gram_data_power hx C hm hd wc
  change width D+width C+width H+width (intMatrixRat U)+zwidth z+
    (width (intMatrixRat U)+zwidth z+d)+(1+d*(2*(width D+width (intMatrixRat U))+1))+
    (1+m*(2*G+1)+(3*G+2)+(2*G+1)+G) ≤ x^(e+220)
  calc
    _ ≤ x^e+x^(e+68)+x^(e+116)+x^(e+68)+x^(e+156)+(x^(e+68)+x^(e+156)+x)+
        (1+x*(2*(x^e+x^(e+68))+1))+
        (1+x*(2*x^(e+108)+1)+(3*x^(e+108)+2)+(2*x^(e+108)+1)+x^(e+108)) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

theorem short_final_ledger {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) {w : Window} (fit : (shortBudget child D).fits w) :
    let k := half d
    let r := C5.slide (@basicMV) D k
    let q := C5.query (@basicMV) (projected (@basicMV) D k)
    (r.localOps+q.localOps+arithmeticFee (measure (@basicMV) D k)).size ≤ (w.env 0).width ∧
      (max r.peak q.peak).size ≤ (w.env 0).width := by
  intro k r q
  let s := shortVia (@basicMV) D k
  have wi := fit.2
  change shortWords m d (width D)+_+2 ≤ _ at wi
  have num : s.work.size ≤ (w.env 0).width := (short_work_bits D large ad).trans (by omega)
  have ops : s.localOps.size ≤ (w.env 0).width := (Nat.size_le_size (Nat.le_add_right s.localOps _)).trans num
  have pk : s.peak.size ≤ (w.env 0).width :=
    (Nat.size_le_size (Top.FillPeak.shortGood (@basicMV) (fun B => Top.FillPeak.basicGood B) D k)).trans num
  have shape := SlideShort.model (@basicMV) D k
  change s=_ at shape
  rw [shape] at ops pk
  exact ⟨ops,(Nat.size_le_size (le_max_left (max r.peak q.peak) _)).trans pk⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
