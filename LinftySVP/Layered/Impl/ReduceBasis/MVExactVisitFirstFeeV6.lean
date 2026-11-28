import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitMetersV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveOperands
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCounters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

/-- The first five scans run on their actual matrix planes. Their accumulated
cost, including the old local and peak registers, fits the original window. -/
theorem visit_first_fee_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let s := conditionPrefix B j
    let xs := firstMeters B s.out p fp (visitNode p B j) (d-j)
    Top.PRule w (code firstFeeText) (parentFeeWrites fp)
      ([reg 14 fp,field fp 12 s.localOps,field fp 13 s.peak]++xs.flatMap (parentTermArgs fp))
      [field fp 12 (visitOldOps B j),field fp 13 (visitOldPeak B j)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro fp s xs
  let a := visitPlanesAt p B j
  let r := d-j
  let n := firstWidth B s.out r
  have nEq : (xs.map Meter.amount).sum=n := by
    simp [xs,firstMeters,n,firstWidth,Meter.amount,Mapped.change_width,Nat.add_assoc,r]
  have fee := visit_model_debits B j
  have firstWork : arithmeticFee n ≤ (conditionAt B s.out r).work := by
    rw [fee.2]; dsimp only [n,s,r]; omega
  have total : s.localOps+arithmeticFee n ≤ (exactMV B).work := by
    have room := reserve_prefix_work B (j+1) (by omega)
    rw [(prefix_succ B j hj),work_bind] at room
    have loc : s.localOps ≤ s.work := Nat.le_add_right .. 
    change s.work+(conditionAt B s.out r).work ≤ _ at room
    omega
  have wide : reserveWords m d (width B) ≤ (w.env 0).width := by
    have w₀ := fit.2; change reserveWords m d (width B)+_+2 ≤ _ at w₀; omega
  have wnWord : n≤(w.env 0).width := by
    have bundle := reserve_visit_operands B ad hj
    have small : n ≤ visitOperandBits B j := by
      dsimp only [n,firstWidth,visitOperandBits,visitDual,r,s]; omega
    have mult := Nat.le_mul_of_pos_left (4*visitOperandBits B j+4) (show 0 < m+d+2 by omega)
    omega
  have sizeN : n.size≤(w.env 0).width := (show n.size ≤ n from Nat.size_le.mpr Nat.lt_two_pow_self).trans wnWord
  have maxW : (max s.peak n).size≤(w.env 0).width := by
    rcases le_total s.peak n with h|h
    · rw [max_eq_right h]; exact sizeN
    · rw [max_eq_left h]; exact ((reserve_prefix_counters B ad j hj.le).2.2.trans wide)
  have height : reserveTop p B≤w.hi := fit.1
  obtain ⟨base,fresh,hi,dim⟩ := visit_frame_room p B hp ad hj
  change fp+96≤visitNode p B j at base
  have cur := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at cur
  have md : m ≤ m*d := Nat.le_mul_of_pos_right m ad.positive
  have origin : p+2*(m*d)=fp := by dsimp [fp]; ring
  have ranks : r<w.hi := by dsimp [r]; omega
  have ptr : a.stop=visitWork p B j := rfl
  have mk {rows' cols'} (A : Mat rows' cols') (ms ds bs addr : ℕ) (ms' : ms<96) (ds' : ds<96) (bs' : bs<96)
      (ma : rows'<w.hi) (da : cols'<w.hi) (ph : 257<addr) (ptrHi : addr<w.hi)
      (last : addr+2*(rows'*cols')≤w.hi) (cost : width A≤n) :
      visitMeterFits w (.matrix ms ds bs addr A) :=
    ⟨ms',ds',bs',ph,ptrHi,last,ma,da,C5.Widths.entry_of_width A (cost.trans wnWord)⟩
  have fits (x : Meter) (hit : x∈xs) : visitMeterFits w x := by
    simp only [xs,firstMeters,List.mem_cons,List.not_mem_nil,or_false] at hit
    dsimp only [a,visitPlanesAt,iterationPlanes] at ptr
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact mk _ _ _ _ _ (by decide) (by decide) (by decide) (by omega) (by omega) hp (by omega) (by omega)
        (by dsimp only [n,firstWidth]; omega)
    · apply mk _ _ _ _ _ (by decide) (by decide) (by decide) (by omega) (by omega)
      all_goals dsimp only [iterationPlanes,n,firstWidth,r] <;> omega
    · apply mk _ _ _ _ _ (by decide) (by decide) (by decide) (by omega) ranks
      all_goals dsimp only [iterationPlanes,n,firstWidth,r] <;> omega
    · apply mk _ _ _ _ _ (by decide) (by decide) (by decide) (by omega) ranks
      all_goals dsimp only [iterationPlanes,n,firstWidth,r] <;> omega
    · apply mk _ _ _ _ _ (by decide) (by decide) (by decide) (by omega) (by omega)
      all_goals simp (config := {failIfUnchanged := false}) only [Mapped.change_width,n,firstWidth,r] <;> omega
  have park : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp)) := by
    simp only [xs,firstMeters,List.flatMap_cons,List.flatMap_nil,parentTermArgs,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true,iterationPlanes]
    repeat' apply And.intro
    all_goals first
      | (apply (park_scalar ..).mpr; simp [termWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
      | (apply park_plane; intro i lo hi; simp [termWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
  have go := visit_meters_in w xs fp s.localOps s.peak (by omega) (by omega) fits park
  rw [nEq] at go
  exact go sizeN ((reserve_work_bits B ad total).trans wide) maxW

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
