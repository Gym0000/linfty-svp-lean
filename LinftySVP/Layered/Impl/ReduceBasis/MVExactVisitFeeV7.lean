import LinftySVP.Layered.Impl.ReduceBasis.SlideOuterFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitLedgerV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactConcreteVisitsV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlideGramSize (Common inverseWidth)
open private SlideMemory.wholeWidth SlideMemory.overhead SlideMemory.wrappers_le from LinftySVP.Layered.Impl.ReduceBasis.SlideChangeFundingV2
open private SlideVisitV2.volume_le SlideVisitV2.polys SlideVisitV2.large_width from LinftySVP.Layered.Impl.ReduceBasis.SlideOuterFundingV2
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.install_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide

private theorem factorCommon {d s t} (U Z : Change d) (unit : IsUnit U.det)
    (wu : width (intMatrixRat U) ≤ s) (wz : Common (intMatrixRat (combine U Z)) t) :
    Common (intMatrixRat Z) (inverseWidth d s+t+d) := by
  have eq : intMatrixRat (combine U Z)=intMatrixRat U*intMatrixRat Z := by
    simp only [combine,intMatrixRat,Matrix.map_mul]
  have recover : (intMatrixRat U)⁻¹*intMatrixRat (combine U Z)=intMatrixRat Z := by
    rw [eq,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (C5.ArithmeticProof.cast_unit U unit),Matrix.one_mul]
  exact recover ▸ ((Common.input _).mono wu).inv.mul wz

theorem visitCombineCharge {r d s} (U : Change d) (X T : Change r) (rd : r≤d)
    (unit : IsUnit U.det) (xu : IsUnit X.det) (room : 3*d+6≤ s)
    (wu : width (intMatrixRat U)≤ s) (wx : width (intMatrixRat X)≤ s)
    (out : width (intMatrixRat (combine U (embed (d := d) 0 (combine X T))))≤ s) :
    combineFee r (width (intMatrixRat X)+width (intMatrixRat T)) ≤ 4*(s+2)^8 := by
  let Z := combine X T
  let E := embed (d := d) 0 Z
  have first := factorCommon U E unit wu ((Common.input _).mono out)
  have sub : (intMatrixRat E).submatrix (Fin.castLE rd) (Fin.castLE rd) = intMatrixRat Z := by
    ext i j
    simp [E,embed,intMatrixRat,Matrix.submatrix,Fin.castLE,i.isLt,j.isLt]
  have inner := first.select (Fin.castLE rd) (Fin.castLE rd)
  rw [sub] at inner
  have cap := SlideMemory.wholeWidth _ (factorCommon X T xu wx inner)
  let H := s+(2*d+1+2*(2*d+1)+d*d*(6*(inverseWidth d s+(inverseWidth d s+s+d)+d)+3))
  have inv : inverseWidth r s ≤ inverseWidth d s := by unfold inverseWidth; gcongr
  have times : width (intMatrixRat X)+width (intMatrixRat T)≤H := Nat.add_le_add wx (cap.trans (by gcongr))
  apply (SlideMemory.wrappers_le r _).2.trans
  apply (show SlideMemory.overhead r _ ≤ SlideMemory.overhead d H by
    dsimp only [SlideMemory.overhead,SlideProduct.productFee,SlideArrayCost.dotFee,SlideFrameCopy.copyFee]; gcongr).trans
  dsimp only [H]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le room
  simp only [SlideMemory.overhead,SlideProduct.productFee,SlideArrayCost.dotFee,SlideFrameCopy.copyFee,inverseWidth]
  ring_nf
  omega

def visitInstallCredit {m d} (B : Mat m d) (j : ℕ) :=
  let D := visitDual B j
  SlideOracleV2.extra D+SlideAsk.overhead D (childRun D).out
def visitInstallAllowance {m d} (B : Mat m d) (j : ℕ) :=
  (visitInstalled B j).work-visitInstallCredit B j

def visitSecondFee {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let xs := secondMeters (visitLifted B j) (visitInstalled B j).out (visitReturned B j) (visitPlanesAt p B j)
  4+((xs.map Meter.timeBound).sum+29)

def visitAfterInstallFee {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let r := d-j
  let P := visitProjectedBasis B j
  let X := visitReturned B j
  let T := lll (visitLifted B j)
  let U := (conditionPrefix B j).out
  let E := embed (d := d) 0 (visitCombined B j)
  returnFee (visitInstalled B j).out+(applyFee m r (width P+width (intMatrixRat X))+
    (visitSecondFee p B j+(T.work+SlideLLL.wrapperFee m r+
    (combineFee r (width (intMatrixRat X)+width (intMatrixRat T.out))+
    (embedFee d (width (intMatrixRat U)+width (intMatrixRat E))+(tidyFrameFee B (visitLastChange B j)+0))))))

theorem visit_install_credit {m d} (B : Mat m d) (j : ℕ) :
    visitInstallCredit B j+visitInstallAllowance B j=(visitInstalled B j).work := by
  let D := visitDual B j
  let a : SlidePort.Args m (d-j) := {basis := D, coeff := (childRun D).out}
  have pay := SlidePlacedInstall.fundedStart a 258
  have fee : visitInstallCredit B j ≤ SlidePlacedInstall.startUsed a 258 := by
    dsimp only [SlidePlacedInstall.startUsed,visitInstallCredit,a,D]
    omega
  have enough : visitInstallCredit B j ≤ (visitInstalled B j).work := by
    change visitInstallCredit B j ≤ (C5.install a.basis a.coeff).work
    rw [(SlideInstall.install_model a)]
    change visitInstallCredit B j ≤ arithmeticFee (SlideInstall.measureArg a)+_+_+_
    change SlidePlacedInstall.startUsed a 258 ≤ arithmeticFee (SlideInstall.measureArg a) at pay
    omega
  unfold visitInstallAllowance
  omega

private theorem armAllowance {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let D := visitDual B j
    visitArmFee B j ≤ (childRun D).work+visitInstallCredit B j+400+SlideFrameCopy.copyFee (2*(m*(d-j))) := by
  intro D
  by_cases small : d-j<4
  · simp only [visitArmFee,visitInstallCredit,childRun,small,ite_true,smallArmFee,SlideAsk.overhead,askSetupCost,
      SlideAsk.prepareFee,D,C5.query] <;> omega
  · have good := visit_admissible B ad hj
    have volume := (SlideVisitV2.volume_le D (half (d-j)) good).trans
      (SlideVisitV2.polys (SlideVisitV2.large_width D (by omega) good.columns_le_rows)).1
    simp only [visitArmFee,small,ite_false,largeArmFee,longOpeningFee,visitInstallCredit,childRun,
      SlideOracleV2.extra_eq,D] at *
    omega

private theorem visitLastInput {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    tidyFrameFee B (visitLastChange B j)+lastInputDebit B j ≤ 16*(SlideTidy.costArg B (visitLastChange B j)+2)^8 := by
  let A := visitLastChange B j
  have cost := last_tidy_balance B A ad
  rw [SlidePlacedInstall.tidyBill] at cost
  change 4*(tidyFrameFee B A+inputFee B (C5.tidy B A).out) ≤ 64*(SlideTidy.costArg B A+2)^8 at cost
  change tidyFrameFee B A+lastInputDebit B j ≤ 16*(SlideTidy.costArg B A+2)^8
  by_cases last : j+1=d
  · have eq := visitTidyOutput B hj
    rw [last] at eq
    change (conditioner B).out=(C5.tidy B A).out at eq
    rw [lastInputDebit,ite_eq_left last,eq]
    omega
  · simp only [lastInputDebit,last,ite_false,Nat.add_zero]
    omega

theorem visitNumericalFee {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    bookedVisitFee p B j+(visitInstallAllowance B j+visitAfterInstallFee p B j) ≤ visitAllowance B j := by
  let r := d-j
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let P := visitProjectedBasis B j
  let D := visitDual B j
  let I := visitInstalled B j
  let X := visitReturned B j
  let T := lll (visitLifted B j)
  let Z := visitCombined B j
  let E := embed (d := d) 0 Z
  let A := visitLastChange B j
  let a := firstWidth B U r
  let b := visitSecondWidth B j
  let c := SlideTidy.costArg B A
  let s := max a (max b c)
  have powers {x y : ℕ} (h : x≤y) := Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 8
  have rd : r≤d := Nat.sub_le ..
  have pr : 0<r := by dsimp only [r]; omega
  have u := prefix_unit B j
  have vu : IsUnit I.out.det := C5.install_unit_all _ _
  have xu : IsUnit X.det := C5.return_unit_all I.out vu
  have cc : SlideOracleV2.Admissible C := ⟨ad.positive,ad.columns_le_rows,fullColRank_mul_intMatrix B ad.independent U u⟩
  have pp : SlideOracleV2.Admissible P := ⟨pr,rd.trans ad.columns_le_rows,C5.block_rank C cc.independent 0 r (by omega)⟩
  have ⟨ab,cw,pw,dw⟩ : width B+width (intMatrixRat U) ≤ a ∧ width C≤a ∧ width P≤a ∧ width D≤a := by
    dsimp only [a,C,P,D,visitProjectedBasis,visitDual,r,U,firstWidth]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  have ⟨vw,xw⟩ : width (intMatrixRat I.out)≤b ∧ width (intMatrixRat X)≤b := by
    dsimp only [b,I,X,visitSecondWidth,secondWidth]
    exact ⟨by omega,by omega⟩
  have aw : width (intMatrixRat A)≤c := by dsimp only [c,SlideTidy.costArg]; omega
  have dims := widthRoom B ad
  have mpos := ad.columns_le_rows
  have low : 3*d+6≤a := by omega
  have ma : m≤a := by omega
  have da : d≤a := by omega
  have wideS : (s+2)^8≤(a+2)^8+(b+2)^8+(c+2)^8 := by
    have h := mergePowers (a := a) (b := max b c)
    have k := mergePowers (a := b) (b := c)
    dsimp only [s]; omega
  have ux := (Nat.le_add_left (width (intMatrixRat U)) (width B)).trans ab
  have comb := visitCombineCharge U X T.out rd u xu (low.trans (le_max_left ..)) (ux.trans (le_max_left ..))
    (xw.trans ((le_max_left ..).trans (le_max_right a _))) (aw.trans ((le_max_right ..).trans (le_max_right a _)))
  have emb := (embeddedFunded U E u (ux.trans (le_max_left a (max b c)))
    (aw.trans ((le_max_right ..).trans (le_max_right a _))) (low.trans (le_max_left ..))).1
  change combineFee r (width (intMatrixRat X)+width (intMatrixRat T.out))≤4*(s+2)^8 at comb
  change embedFee d (width (intMatrixRat U)+width (intMatrixRat E))≤4*(s+2)^8 at emb
  have blk := (blockFraction C cc rd).trans (Nat.mul_le_mul_left 4 (powers cw))
  have rev := (reverseFunded P pp).trans (Nat.mul_le_mul_left 8 (powers pw))
  have ret := (returnFunded I.out pr vu).trans (Nat.mul_le_mul_left 8 (powers vw))
  have prod := productFromTwo ma (rd.trans da) (Nat.add_le_add pw xw) (by omega)
  let m₁ := firstMeters B U p (p+2*m*d) (visitNode p B j) r
  let m₂ := secondMeters (visitLifted B j) I.out X (visitPlanesAt p B j)
  have first := meterBound m₁ a 5 (by simp [m₁,a,firstMeters,firstWidth,Meter.amount,Mapped.change_width,Nat.add_assoc]) (by simp [m₁,firstMeters])
  have second := meterBound m₂ b 3 (by simp [m₂,b,I,X,visitSecondWidth,secondWidth,secondMeters,Meter.amount,Mapped.change_width,Nat.add_assoc]) (by simp [m₂,secondMeters])
  have administrative : 41+243+15+25+31+400+SlideFrameCopy.copyFee (2*(m*r))+SlideLLL.wrapperFee m r+
      (33+5*(100*(a+2)^3))+applyFee m d (width B+width (intMatrixRat U)) ≤ 8*(a+2)^8 := by
    have app := SlideShort.applyFee_polynomial ma da ab
    rw [SlideLLL.wrapper_eq]
    have mr := Nat.mul_le_mul ma (rd.trans da)
    have rr := Nat.mul_le_mul (rd.trans da) (rd.trans da)
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 6≤a by omega)
    have money : 1200+80*(a*a)+500*(a+2)^3+500*(a+2)^4≤8*(a+2)^8 := by rw [hz]; ring_nf; omega
    dsimp only [SlideFrameCopy.copyFee]
    omega
  have mn : 33+3*(100*(b+2)^3) ≤ 5*(b+2)^8 := by
    have h := widthRoom (intMatrixRat X) (SlideOracleV2.admissible_of_rank _ pr
      (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit X xu).ne_zero))
    obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (show 6≤b by omega)
    rw [e]; ring_nf; omega
  have db := visit_model_debits B j
  have arm := armAllowance B ad hj
  have ic := visit_install_credit B j
  have hist := (visit_record_debit D (visit_admissible B ad hj)).trans (Nat.mul_le_mul_left 2 (powers dw))
  have fin := visitLastInput B ad hj
  rw [visitAllowance,db.2,SlidePlacedInstall.tidyBill]
  change bookedVisitFee p B j+(_+_) ≤ 64*(a+2)^8+(childRun D).work+I.work+64*(b+2)^8+T.work+64*(c+2)^8-
    (64+63*(childRun D).calls.length+lastInputDebit B j)
  change (projectionFee B j+((4+((m₁.map Meter.timeBound).sum+29))+15)+visitArmFee B j+25+31)+
    (visitInstallAllowance B j+(returnFee I.out+(applyFee m r (width P+width (intMatrixRat X))+
    ((4+((m₂.map Meter.timeBound).sum+29))+(T.work+SlideLLL.wrapperFee m r+
      (combineFee r (width (intMatrixRat X)+width (intMatrixRat T.out))+
      (embedFee d (width (intMatrixRat U)+width (intMatrixRat E))+(tidyFrameFee B A+0)))))))) ≤ _
  change 41+(243+(applyFee m d (width B+width (intMatrixRat U))+0))+(SlideShort.blockFee C r+(reverseFee P+0))+
    _+_+25+31+_ ≤ _
  change visitArmFee B j ≤ (childRun D).work+visitInstallCredit B j+400+SlideFrameCopy.copyFee (2*(m*r)) at arm
  change visitInstallCredit B j+visitInstallAllowance B j=I.work at ic
  change tidyFrameFee B A+lastInputDebit B j≤16*(c+2)^8 at fin
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
