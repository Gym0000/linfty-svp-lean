import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelGeometry
import LinftySVP.Layered.Impl.ReduceBasis.Kern3DualWidths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths SlideGramSize Preprocessing FasterSVP.GDD26
open private basicCoeffPower linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide

private theorem raiseFactor {x i j s : ℕ} (hx : 0<x) (ij : i≤j) : x^i*s ≤ x^j*s :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx ij)

private theorem extraTwo {x s t e : ℕ} (hx : 8≤x) (pos : 0<s) (ht : t≤x^e*s) :
    t+2 ≤ x^(e+1)*s := by
  have nonzero : 0<x^e*s := by positivity
  have push := Nat.mul_le_mul_right (x^e*s) (by omega : 3≤x)
  rw [pow_succ',Nat.mul_assoc]
  omega

private theorem fuelOfWidth {m r x s} (B : Mat m r) (rank : FullColRank B) (hx : 8≤x)
    (rx : r≤x) (xs : x ≤ s) (wb : width B ≤ x^84*s) : LLL.initialFuel B ≤ x^96*s := by
  let b := x^84*s
  have xb : x ≤ b := xs.trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply (fuel_explicit B rank).trans
  calc
    _ ≤ 4*(6*b*x*x+2) := by gcongr
    _ ≤ x^4*b := by
      generalize b = t at xb ⊢
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le xb
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
      ring_nf
      omega
    _ = x^(4+84)*s := by dsimp only [b]; rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := raiseFactor (by omega) (by decide)

/-- At every recorded basic query: the preparation LLL and the actual
projected free tail of install, with the basic oracle's returned head. -/
theorem short_query_fuels {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    let A := applyChange q.basis (completion (basicMV q.basis).out)
    let T := C5.block A 1 (q.rank-1)
    LLL.initialFuel q.basis ≤ shortCells₂ m d (width D) ∧ LLL.initialFuel T ≤ shortCells₂ m d (width D) := by
  intro A T
  let x := m+d+2
  let s := width D+2
  obtain ⟨hx,xs⟩ := shortScaleBounds D large ad
  have grow (n : ℕ) : x ≤ x^n*s := xs.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨ms,rs,_,_,dom⟩ := shortQueryDimensions D large ad q hit
  have wb : width q.basis ≤ x^17*s := short_visited_width D large ad q hit
  have wc : width (intMatrixRat (completion (basicMV q.basis).out)) ≤ x^(56+1)*(width q.basis+2) := by
    apply linearize (k := 56) (by omega)
    intro e base
    exact completion_power (by omega) _ dom.positive rs
      (basicCoeffPower (by omega) q.basis dom.independent dom.positive ms rs base)
  have cu : width (intMatrixRat (completion (basicMV q.basis).out)) ≤ x^75*s := by
    apply wc.trans
    calc
      _ ≤ x^57*(x^18*s) := Nat.mul_le_mul_left _ (extraTwo hx (by omega : 0<s) wb)
      _ = _ := by rw [←Nat.mul_assoc,←pow_add]
  let u := x^75*s
  have dim : q.rank ≤ u := rs.trans (grow 75)
  have bound : Common A (x^76*s) := by
    apply ((Common.input q.basis).mul (Common.input (intMatrixRat (completion (basicMV q.basis).out)))).mono
    calc
      _ ≤ u+u+u := Nat.add_le_add (Nat.add_le_add (wb.trans (raiseFactor (by omega) (by decide : 17≤75))) cu) dim
      _ = 3*u := by omega
      _ ≤ x*u := Nat.mul_le_mul_right u (by omega)
      _ = _ := by dsimp only [u]; rw [←Nat.mul_assoc,←pow_succ']
  have full := fullColRank_mul_intMatrix q.basis dom.independent _ (C5.completion_unit_all (basicMV q.basis).out)
  have inside : 1+(q.rank-1) ≤ q.rank := by have := dom.positive; omega
  have tail := short_block_common A full bound hx ms rs (grow 76) 1 (q.rank-1) inside
  rw [←Nat.mul_assoc,←pow_add] at tail
  have tw := short_common_width tail hx ms ((Nat.sub_le ..).trans rs) (grow 80)
  rw [←Nat.mul_assoc,←pow_add] at tw
  exact ⟨(fuelOfWidth q.basis dom.independent hx rs xs (wb.trans (raiseFactor (by omega) (by decide)))).trans (le_max_right ..),
    (fuelOfWidth T (block_rank A full 1 _ inside) hx ((Nat.sub_le ..).trans rs) xs tw).trans (le_max_right ..)⟩

/-- The LLL following the dual oracle uses the returned unimodular matrix.
The occurrence test is on the reversed dual basis passed to that oracle. -/
theorem short_dual_fuel {m d rows r} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (P : Mat rows r) (full : FullColRank P)
    (hit : SlideHistory.record (@basicMV) (reverseDual P) ∈ (shortVia (@basicMV) D (half d)).calls) :
    LLL.initialFuel (Kern3.dualBasis (@basicMV) P) ≤ shortCells₂ m d (width D) := by
  let x := m+d+2
  let s := width D+2
  obtain ⟨hx,xs⟩ := shortScaleBounds D large ad
  let q := SlideHistory.record (@basicMV) (reverseDual P)
  obtain ⟨ms,rs,_,_,dom⟩ := shortQueryDimensions D large ad q hit
  have wc : width (Kern3.dualBasis (@basicMV) P) ≤ x^48*(width (reverseDual P)+2) := by
    apply linearize (k := 47) (by omega)
    intro e start
    exact Kern3.dualBasis_power (by omega) (@basicMV) P full dom.positive (basic_exact r) ms rs start
  apply (fuelOfWidth _ (Kern3.dualBasis_rank (@basicMV) P full) hx rs xs _).trans (le_max_right ..)
  apply wc.trans
  calc
    _ ≤ x^48*(x^18*s) := Nat.mul_le_mul_left _ (extraTwo hx (by omega) (short_visited_width D large ad q hit))
    _ = x^(48+18)*s := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := raiseFactor (by omega) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
