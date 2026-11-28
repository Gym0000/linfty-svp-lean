import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveBounds
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallMath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths SlideInstall
open private basicCoeffPower linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide

def shortInstallPeak {m d} (a : SlidePort.Args m d) :=
  let M := C5.completion a.coeff
  let T := tailBasis a
  let t := lll T
  let Z := finalChange a
  max (width a.basis) (max (zwidth a.coeff) (max (width (intMatrixRat M)) (max (width (shifted a))
    (max (width T) (max (width (intMatrixRat t.out)) (max (width (intMatrixRat (embed (d := d) 1 t.out)))
    (max (width (intMatrixRat Z)) (max (width (applyChange a.basis Z)) (width (intMatrixRat (C5.tidy a.basis Z).out))))))))))

/-- All dense matrices involved in the install at this query have a common
linear word bound; the projected tail has a separate, smaller LLL bound. -/
theorem shortInstallBounds {m d r} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (H : Mat m r) (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls) :
    let x := m+d+2
    let a := SlidePrimal.childArgs (@basicMV) H
    let T := tailBasis a
    shortInstallPeak a ≤ x^233*(width D+2) ∧ width T ≤ x^109*(width D+2) := by
  intro x a T
  have hx : 8 ≤ x := (shortScaleBounds D large ad).1
  have two : 2 ≤ x := by omega
  obtain ⟨hm,hd,_,_,dom⟩ := shortRecordDimensions D large ad H hit
  let M := C5.completion a.coeff
  let E := embed (d := r) 1 (lll T).out
  let Z := finalChange a
  have full := fullColRank_mul_intMatrix H dom.independent M (C5.completion_unit_all _)
  have pos := dom.positive
  have calcWords (e : ℕ) (input : width D ≤ x^e) :
      shortInstallPeak a ≤ x^(e+232) ∧ width T ≤ x^(e+108) := by
    have start : width a.basis ≤ x^(e+20) :=
      shortWidthPower (k := 17) two input (short_visited_width D large ad _ hit)
    have z := basicCoeffPower two H dom.independent pos hm hd start
    have cm : width (intMatrixRat M) ≤ x^(e+76) := completion_power two a.coeff pos hd z
    have y : width (shifted a) ≤ x^(e+100) := by
      change width (H * intMatrixRat M) ≤ x^(e+100)
      simpa only [show max (e+20) (e+76)=e+76 by omega,Nat.add_assoc] using
        product_power two H (intMatrixRat M) hm hd hd start cm
    have tail : width T ≤ x^(e+108) := shortBlockPower _ full hx (by omega : 1 ≤ e+100) hm hd y 1 (r-1) (by omega)
    have v := (lll_output_power two T (block_rank _ full 1 _ (by omega)) hm ((Nat.sub_le ..).trans hd) tail).2
    have em : width (intMatrixRat E) ≤ x^(e+184) := embed_power (d := r) two 1 (lll T).out hd v
    have prod : width (intMatrixRat Z) ≤ x^(e+208) := by
      simpa only [Z,finalChange,installed,combine,intMatrixRat,Matrix.map_mul,E,M,T,
        show max (e+76) (e+184)=e+184 by omega,Nat.add_assoc] using
        product_power two (intMatrixRat M) (intMatrixRat E) hd hd hd cm em
    have cur : width (applyChange H Z) ≤ x^(e+232) := by
      simpa only [C5.applyChange_eq,show max (e+20) (e+208)=e+208 by omega,Nat.add_assoc] using
        product_power two H _ hm hd hd start prod
    have eq : (C5.primal (@basicMV) H).out=(C5.tidy H Z).out := by
      rw [show (C5.primal (@basicMV) H).out=(C5.install H (basicMV H).out).out by simp only [C5.primal,Bind.bind,C5.query]]
      change (C5.install a.basis a.coeff).out=_
      rw [SlideInstall.install_model]
      rfl
    have res := shortSubPower (@basicMV) H dom.independent pos (basic_exact _) two hm hd start false
    change width (intMatrixRat (C5.primal (@basicMV) H).out) ≤ _ at res
    rw [eq] at res
    refine ⟨?_,tail⟩
    simp only [shortInstallPeak,max_le_iff]
    exact ⟨raise two start (by omega),raise two z (by omega),raise two cm (by omega),raise two y (by omega),
      raise two tail (by omega),raise two v (by omega),raise two em (by omega),raise two prod (by omega),
      cur,raise two res (by omega)⟩
  exact ⟨linearize (k := 232) two _ (fun e h => (calcWords e h).1),
    linearize (k := 108) two _ (fun e h => (calcWords e h).2)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
