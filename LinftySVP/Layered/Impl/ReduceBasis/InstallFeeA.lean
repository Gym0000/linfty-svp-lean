import LinftySVP.Layered.Impl.ReduceBasis.InstallFeeAHead
import LinftySVP.Layered.Impl.ReduceBasis.InstallFeeAPrices
import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Root

/-! Settlement of the install transaction on the coefficient returned by
selectCoeff. Dense completion, meters and the child LLL retain their exact
allowance terms. Tidy pays the four other numeric stages and its own frame. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Model C5 Preprocessing FasterSVP.GDD26 SlideGramSize
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide

/-- Widths in the three charged kernels, expressed in the dimensions and
the same tidy debit. Inverting the completion recovers the embedded operand
even when it cancels in the product returned to tidy. -/
theorem selected_install_operand_bounds {m d} (M : Mat m d) (ad : SlideOracleV2.Admissible M) :
    let a := installArgs M (selectCoeff M).out
    let U := SlideInstall.installed a
    let Z := embed (d := d) 1 (lll (SlideInstall.tailBasis a)).out
    let s := SlideTidy.costArg M (SlideInstall.finalChange a)
    let v := (m*d+1)*(d+1)*(s+2)
    width (SlideInstall.shifted a)+2 ≤ 10*v ∧
      width M+width (intMatrixRat U)+1 ≤ 11*v^2 ∧
      width (intMatrixRat U)+width (intMatrixRat Z)+1 ≤ 330*v^2 := by
  intro a U Z s v
  let F := SlideInstall.finalChange a
  let t := s+2
  let l := d+1
  have rd : d ≤ m*d := Nat.le_mul_of_pos_left _ (ad.positive.trans_le ad.columns_le_rows)
  have dd : d*d ≤ m*d := Nat.mul_le_mul_right d ad.columns_le_rows
  have wm : width M ≤ s := by dsimp only [s,SlideTidy.costArg]; omega
  have floor : 3 ≤ t := by
    have := SlideLLL.dimCharge M
    dsimp only [t]; omega
  have tl : t ≤ l*t := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have tv : t ≤ v := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have lv : l ≤ v := (Nat.le_mul_of_pos_left l (Nat.succ_pos (m*d))).trans
    (Nat.le_mul_of_pos_right _ (show 0 < t by omega))
  have uc : Common (intMatrixRat U) ((s+1)*d) := selected_completion_common M ad
  have productCap : width M+(s+1)*d+d ≤ l*t := by
    apply (Nat.add_le_add_right (Nat.add_le_add_right wm _) _).trans
    dsimp only [l,t]; ring_nf; omega
  have uw := install_common_width (uc.mono (show (s+1)*d ≤ l*t by omega)) rd rd dd (floor.trans tl)
  have shifted := install_common_width (((Common.input M).mul uc).mono productCap) (Nat.le_mul_of_pos_right _ ad.positive) rd le_rfl (floor.trans tl)
  have Uwidth : width (intMatrixRat U)+2 ≤ 10*v := by simpa only [v,l,t,mul_assoc] using uw
  have Awidth : width (SlideInstall.shifted a)+2 ≤ 10*v := by
    change width (M*intMatrixRat U)+2 ≤ 10*v
    simpa only [v,l,t,mul_assoc] using shifted
  have fc : Common (intMatrixRat (combine U Z)) s := (Common.input (intMatrixRat F)).mono (by (dsimp only [s,F,SlideTidy.costArg]; omega))
  have zc := install_factor_common U Z (C5.completion_unit_all _) uc fc
  have zcap : inverseWidth d ((s+1)*d)+s+d ≤ 32*l^2*t := by
    dsimp only [inverseWidth,l,t]; ring_nf; omega
  have zfloor : 3 ≤ 32*l^2*t :=
    floor.trans (Nat.le_mul_of_pos_left _ (by dsimp [l]; positivity))
  have zw := install_common_width (zc.mono zcap) rd rd dd zfloor
  have Zwidth : width (intMatrixRat Z)+2 ≤ 320*v*l := by
    apply zw.trans_eq
    dsimp only [v,l,t]; ring
  have vl : v*l ≤ v^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ lv
  have vv : v ≤ v^2 := Nat.le_self_pow (by decide) _
  have wz := Zwidth.trans (by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 320 vl)
  exact ⟨Awidth,by dsimp only [t] at tv; omega,by omega⟩

private theorem install_price_sum {q l t : ℕ} (hq : 10*q ≤ t) (hl : 20*l ≤ t) :
    1000*(q*l)*(11*(q*l*t)^2) + 1000000*(q*l)*(10*(q*l*t))^2 +
      1000*(q*l)*(330*(q*l*t)^2) ≤ 16*t^8 := by
  have share : 200*(q*l) ≤ t^2 := by
    calc 200*(q*l) = (10*q)*(20*l) := by ring
         _ ≤ t*t := Nat.mul_le_mul hq hl
         _ = _ := by ring
  calc
    _ = 100341000*(q*l)^3*t^2 := by ring
    _ ≤ (16*200^3)*(q*l)^3*t^2 := by gcongr <;> decide
    _ = 16*(200*(q*l))^3*t^2 := by ring
    _ ≤ 16*(t^2)^3*t^2 := by gcongr
    _ = _ := by ring

/-- The entire numeric remainder uses at most 24 of tidy's 64 units at
its eighth power: 16 for apply, block, wrapper and embed, 8 for tidy's frame. -/
theorem selected_install_numeric_fee {m d} (M : Mat m d) (ad : SlideOracleV2.Admissible M) :
    let z := (selectCoeff M).out
    let a := installArgs M z
    installNumericFee4 M z ≤ 24*(SlideTidy.costArg M (SlideInstall.finalChange a)+2)^8 := by
  intro z a
  let U := SlideInstall.installed a
  let Z := embed (d := d) 1 (lll (SlideInstall.tailBasis a)).out
  let A := SlideInstall.shifted a
  let F := SlideInstall.finalChange a
  let q := m*d+1
  let l := d+1
  let t := SlideTidy.costArg M F+2
  let v := q*l*t
  have mpos := ad.positive.trans_le ad.columns_le_rows
  obtain ⟨bw,aw,ew⟩ := selected_install_operand_bounds M ad
  have ap : SlideMemory.applyFee m d (width M+width (intMatrixRat U))+SlideLLL.wrapperFee m (d-1)
      ≤ 1000*(q*l)*(11*v^2) := by
    apply (install_apply_wrapper_price _ mpos (Nat.sub_le d 1)).trans
    rw [Nat.mul_assoc 1000]
    exact Nat.mul_le_mul_left _ aw
  have bp : SlideShort.blockFee A (d-1) ≤ 1000000*(q*l)*(10*v)^2 := by
    apply (install_block_price A mpos (Nat.sub_le d 1)).trans
    rw [Nat.mul_assoc 1000000]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bw 2)
  have ep : SlidePlacedInstall.embeddedPrice a ≤ 1000*(q*l)*(330*v^2) := by
    apply (install_embed_price d (width (intMatrixRat U)+width (intMatrixRat Z))).trans
    rw [Nat.mul_assoc 1000]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right l (Nat.add_le_add_right (Nat.mul_le_mul_right d ad.columns_le_rows) 1))) ew
  obtain ⟨roomQ,roomL⟩ := install_tidy_room M F ad.positive ad.columns_le_rows
  have pool := install_price_sum roomQ roomL
  change 1000*(q*l)*(11*v^2)+1000000*(q*l)*(10*v)^2+1000*(q*l)*(330*v^2) ≤ 16*t^8 at pool
  have frame := SlideTidy.fundedFrame M F ad
  change SlideMemory.tidyFrameFee M F ≤ 8*t^8 at frame
  change SlideMemory.applyFee m d (width M+width (intMatrixRat U))+SlideShort.blockFee A (d-1)+
    SlideLLL.wrapperFee m (d-1)+SlidePlacedInstall.embeddedPrice a+SlideMemory.tidyFrameFee M F ≤ 24*t^8
  omega

/-- The numeric premise of the cs6 install assembler for every reachable round. -/
theorem installNumericBounds4_holds : InstallNumericBounds4 := by
  intro a A reach j
  let M := roundBlock A j
  have ad : SlideOracleV2.Admissible M :=
    ⟨by omega,Nat.sub_le ..,C5.Widths.projected_rank reach j⟩
  have h := selected_install_numeric_fee M ad
  dsimp only
  rw [SlidePlacedInstall.tidyBill]
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 24 ≤ 64))

/-- With numeric settlement supplied, only the public-window executions
are needed by the existing transaction assembler. -/
theorem installRules_of_windowRuns (runs : InstallWindowRuns4) : InstallRules :=
  installRules_of_runs4 runs installNumericBounds4_holds

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
