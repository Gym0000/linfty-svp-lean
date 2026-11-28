import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelGeometry
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunLedger
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26
open private preparedCoeffPower from LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- Every recorded basic call funds its own preparation and selection.
The word bound includes the operands of the mapped suffix on that query. -/
theorem shortBasicVisitWords {m d i j} (D : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible D) (H : Mat i j)
    (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls) :
    let s := lll H
    Mapped.widthArg H s.out+j+2 ≤ shortWords m d (width D) ∧
      (basicMV H).work.size ≤ shortWords m d (width D) ∧ (lll H).work ≤ (basicMV H).work := by
  intro s
  let x := m+d+2
  let q := SlideHistory.record (@basicMV) H
  let all := shortVia (@basicMV) D (half d)
  obtain ⟨hi,hj,_,_,allowed⟩ := shortRecordDimensions D large ad H hit
  have hx : 2≤x := by dsimp [x]; omega
  have hw := (Nat.size_le_size (Run.recorded_work_le all hit)).trans (short_work_bits D large ad)
  have workEq := congrArg Run.work (Mapped.fields H s)
  change (basicMV H).work=s.localOps+(svpPrepared (applyChange H s.out)).localOps+
      arithmeticFee (Mapped.widthArg H s.out)+(s.calls.map Query.ops).sum at workEq
  refine ⟨?_,hw,by change s.localOps+(s.calls.map Query.ops).sum ≤ _; omega⟩
  let C := applyChange H s.out
  have rank := fullColRank_mul_intMatrix H allowed.independent s.out (lll_unit H)
  apply linearize (k := 255) hx
  intro e wd
  have h : width H ≤ x^(e+20) := shortWidthPower (k := 17) hx wd (short_visited_width D large ad q hit)
  obtain ⟨basis,change⟩ := lll_output_power hx H allowed.independent hi hj h
  have coeff := preparedCoeffPower hx C rank allowed.positive hi hj basis
  change width H+width C+width (intMatrixRat s.out)+zwidth (svpPrepared C).out+j+2 ≤ _
  calc
    _ ≤ x^(e+20)+x^(e+20+58)+x^(e+20+58)+x^(e+20+58+40)+x+2 := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

/-- The copy and every possible positive borrowed slice fit within the
same dense basic arena, including the last coefficient read. -/
theorem shortBasicVisitRoom {m d} (H : Mat m d) (p : ℕ) :
    let fp := Mapped.frame p m d
    let t := Mapped.preparedBase fp d
    let limit := preparedPointerLimit fp (applyChange H (lll H).out)
    let top := p+64*2^d*(m+d+2)^2
    t+2*(m*d)<top ∧ limit+d≤top ∧ m+2*d<top := by
  intro fp t limit top
  let C := applyChange H (lll H).out
  let a := Rank.workAt t m d
  let n := 2^d
  have hn : 1≤n := Nat.one_le_pow _ _ (by decide)
  have count := Nat.mul_le_mul_right d (Rank.rank_size C)
  have bound : Rank.limit t m d ≤ top := SlideOracleV2.basic_heap_bound p m d
  have second : Layer.scratch a m d n+n*d+Filter.footprint d n ≤ top := (le_max_right ..).trans bound
  dsimp only [Layer.scratch,Filter.footprint,a,Rank.workAt,Rank.savedAt] at second
  have le : limit+d≤top := by
    change t+2*m*d+(rankFacets d C).out.length*d+1+d≤top
    change (rankFacets d C).out.length*d ≤ 2*n*d at count
    dsimp only [n] at count hn second
    omega
  rw [Nat.mul_assoc] at second
  exact ⟨by omega,le,by omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
