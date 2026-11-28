import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveVisitWords
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageGramWidths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths FasterSVP.GDD26
open private C5.install_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- Widths of the parent's persisted numerical planes and actual child
answer. The Gram operands use the common-denominator bounds for the matrices
on which projection, reverse-dual, LLL and tidy operate. -/
def visitOperandBits {m d} (B : Mat m d) (j : ℕ) :=
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let P := C5.block C 0 (d-j)
  let D := visitDual B j
  let z := (childRun D).out
  let V := (C5.install D z).out
  let X := returnDual V
  let Y := applyChange P X
  let T := (lll Y).out
  let Z := combine X T
  let E := embed (d := d) 0 Z
  let A := combine U E
  width B+width C+width P+width D+width (intMatrixRat U)+zwidth z+
    width Y+width (intMatrixRat V)+width (intMatrixRat X)+width (intMatrixRat T)+
    width (intMatrixRat Z)+width (intMatrixRat E)+width (intMatrixRat A)+width (applyChange B A)+
    ShortPage.gramData C+ShortPage.gramData P+ShortPage.gramData (intMatrixRat V)+
    ShortPage.gramData Y+ShortPage.gramData (applyChange B A)

theorem reserve_visit_operands {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    (m+d+2)*(4*visitOperandBits B j+4) ≤ reserveWords m d (width B) := by
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  let r := d-j
  have rd : r≤d := Nat.sub_le ..
  have hr := rd.trans hd
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let P := C5.block C 0 r
  let D := visitDual B j
  let z := (childRun D).out
  let V := (C5.install D z).out
  let X := returnDual V
  let Y := applyChange P X
  let T := (lll Y).out
  let Z := combine X T
  let E := embed (d := d) 0 Z
  let A := combine U E
  let F := applyChange B A
  have pc := block_rank C (fullColRank_mul_intMatrix B ad.independent U (prefix_unit B j)) 0 r (by omega)
  have vc := C5.install_unit_all D z
  have xc := C5.return_unit_all V vc
  apply linearize (x := x) (W := width B) (k := 303) hx
  intro e wb
  have padded : width B+2 ≤ x^(e+3) :=
    (Nat.add_le_add_right wb 2).trans (show x^e+2 ≤ x^(e+3) by c5_matrix_bound hx)
  have lift {v : ℕ} (h : v+2 ≤ x^16*(width B+2)) : v ≤ x^(e+19) := by
    apply ((Nat.le_add_right v 2).trans h).trans
    calc
      _ ≤ x^16*x^(e+3) := Nat.mul_le_mul_left _ padded
      _ = x^(e+19) := by rw [← pow_add]; congr 1; omega
  have cw : width C ≤ x^(e+19) := lift (reserve_prefix_width B ad j)
  have pw : width P ≤ x^(e+19) := (reserve_leading_width C rd).trans cw
  have dw : width D ≤ x^(e+19) := lift (reserve_dual_width B ad j)
  have uw : width (intMatrixRat U) ≤ x^(e+60) := (prefix_power hx B ad.independent hm hd wb j).2.2
  obtain ⟨zw,vw⟩ := reserve_child_powers hx D (visit_admissible B ad hj) hm hr dw
  change zwidth z ≤ x^(e+67) at zw
  change width (intMatrixRat V) ≤ x^(e+83) at vw
  have xw : width (intMatrixRat X) ≤ x^(e+123) := KernDual.returnChangePower hx V vc hr vw
  have yw : width Y ≤ x^(e+147) := by
    change width (P*intMatrixRat X) ≤ x^(e+123+24)
    simpa only [Nat.max_eq_right (show e+19≤e+123 by omega)] using product_power hx P (intMatrixRat X) hm hr hr pw xw
  have tw : width (intMatrixRat T) ≤ x^(e+205) := (lll_output_power hx Y (fullColRank_mul_intMatrix P pc X xc) hm hr yw).2
  have zz : width (intMatrixRat Z) ≤ x^(e+79) := (KernDual.tidyChangePowers hx P pc X xc hm hr pw).2.1
  have ew : width (intMatrixRat E) ≤ x^(e+97) := embed_power hx 0 Z hd zz
  have aw : width (intMatrixRat A) ≤ x^(e+121) := by
    rw [show intMatrixRat A=intMatrixRat U*intMatrixRat E by simp only [A,combine,intMatrixRat,Matrix.map_mul]]
    simpa only [Nat.max_eq_right (show e+60≤e+97 by omega)] using product_power hx _ _ hd hd hd uw ew
  have fw : width F ≤ x^(e+145) := by
    change width (B*intMatrixRat A) ≤ x^(e+121+24)
    simpa only [Nat.max_eq_right (show e≤e+121 by omega)] using product_power hx B (intMatrixRat A) hm hd hd wb aw
  have gc := ShortPage.gram_data_power hx C hm hd cw
  have gp := ShortPage.gram_data_power hx P hm hr pw
  have gv := ShortPage.gram_data_power hx (intMatrixRat V) hr hr vw
  have gy := ShortPage.gram_data_power hx Y hm hr yw
  have gf := ShortPage.gram_data_power hx F hm hd fw
  change x*(4*(width B+width C+width P+width D+width (intMatrixRat U)+zwidth z+
    width Y+width (intMatrixRat V)+width (intMatrixRat X)+width (intMatrixRat T)+
    width (intMatrixRat Z)+width (intMatrixRat E)+width (intMatrixRat A)+width F+
    ShortPage.gramData C+ShortPage.gramData P+ShortPage.gramData (intMatrixRat V)+
    ShortPage.gramData Y+ShortPage.gramData F)+4) ≤ x^(e+303)
  calc
    _ ≤ x*(4*(x^e+x^(e+19)+x^(e+19)+x^(e+19)+x^(e+60)+x^(e+67)+x^(e+147)+
        x^(e+83)+x^(e+123)+x^(e+205)+x^(e+79)+x^(e+97)+x^(e+121)+x^(e+145)+
        x^(e+19+40)+x^(e+19+40)+x^(e+83+40)+x^(e+147+40)+x^(e+145+40))+4) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
