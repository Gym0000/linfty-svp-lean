import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitActualKernelsV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTailStateV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFeeV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallBoundsV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open ConditionBank (code)
open private C5.install_unit_all C5.return_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide

section
attribute [local irreducible] C5.conditionPrefix C5.lll C5.install C5.tidy C5.reverseDual

theorem visitActualCombine {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let X := visitReturned B j
    let T := (lll (visitLifted B j)).out
    Top.PRule w (code (SlideMatrices.combine 55 23 25 26)) (visitProductWrites fp q r a.combined)
      [reg 14 fp,field fp 55 r,field fp 23 a.returned,field fp 25 a.reduced,field fp 26 a.combined,
        field fp 11 q,change a.returned X,change a.reduced T]
      [change a.combined (visitCombined B j)] (combineFee r (width (intMatrixRat X)+width (intMatrixRat T))) := by
  intro fp q a r X T
  visit_actual_setup
  have pool := visitOperandPool p B hp ad hj w fit (show r≤ m+d by omega)
  have x : width (intMatrixRat X)≤visitOperandBits B j := by dsimp only [X]; visit_operand
  have t : width (intMatrixRat T)≤visitOperandBits B j := by dsimp only [T]; visit_operand
  have z : width (intMatrixRat (visitCombined B j))≤visitOperandBits B j := by visit_operand
  exact visitCombineIn w X T fp q a.returned a.reduced a.combined 55 23 25 26 high (by omega)
    (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega))
    (Or.inr rfl) (by decide) (by decide) (by decide) (Nat.sub_pos_of_lt hj) (by omega) (limRR.trans_le (fit.1)) x pool.le pool.dot t (z.trans pool.le)

theorem visitActualEmbed {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let U := (conditionPrefix B j).out
    let Z := visitCombined B j
    Top.PRule w (code (SlideMatrices.embedCombine 1 10 40 55 26 27)) (visitProductWrites fp q d a.embedded)
      [reg 14 fp,field fp 1 d,field fp 10 (fp+96),field fp 40 0,field fp 55 r,field fp 26 a.combined,
        field fp 27 a.embedded,field fp 11 q,change (fp+96) U,change a.combined Z]
      [change a.embedded (visitLastChange B j)]
      (embedFee d (width (intMatrixRat U)+width (intMatrixRat (embed (d := d) 0 Z)))) := by
  intro fp q a r U Z
  visit_actual_setup
  have pool := visitOperandPool p B hp ad hj w fit (Nat.le_add_left d m)
  have u : width (intMatrixRat U)≤visitOperandBits B j := by dsimp only [U]; visit_operand
  have z : width (intMatrixRat Z)≤visitOperandBits B j := by dsimp only [Z]; visit_operand
  have e : width (intMatrixRat (embed (d := d) 0 Z))≤visitOperandBits B j := by dsimp only [Z]; visit_operand
  have out : width (intMatrixRat (visitLastChange B j))≤visitOperandBits B j := by visit_operand
  exact visitEmbedCombineIn w U Z fp q (fp+96) a.combined a.embedded 1 10 40 55 26 27 0 high (by omega)
    (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega))
    (Or.inl (by decide)) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
    ad.positive dh (limDD.trans_le (fit.1)) u pool.le pool.dot (by omega) (by omega) (z.trans pool.le) e (out.trans pool.le)

theorem visitActualTidy {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let A := visitLastChange B j
    let l := visitReductionLedger B j
    let s := conditionPrefix B (j+1)
    Top.PRule w (code (SlideMatrices.tidy 0 1 2 27 10)) (lllWrites fp q m d (fp+96))
      [reg 14 fp,field fp 0 m,field fp 1 d,field fp 2 p,field fp 27 a.embedded,field fp 10 (fp+96),
        field fp 11 q,field fp 12 l.1,field fp 13 l.2,SlideMemory.basis p B,change a.embedded A]
      [change (fp+96) s.out,field fp 12 s.localOps,field fp 13 s.peak] (tidyFrameFee B A) := by
  intro fp q a r A l s
  visit_actual_setup
  have pool := visitTailPassWords B ad hj
  have wide := fit.2
  change reserveWords m d (width B)+_+2≤_ at wide
  have pass : Kern4.passWords m d (SlideTidy.costArg B A)≤(w.env 0).width :=
    (Nat.le_add_left ..).trans (pool.trans (by omega))
  have finalState := visitLedgerFinal B hj
  have ops : l.1+(C5.tidy B A).localOps=s.localOps := congrArg Prod.fst finalState
  have peak : max l.2 (C5.tidy B A).peak=s.peak := congrArg Prod.snd finalState
  have words := visitLedgerWords ad hj fit
  have zu : IsUnit (visitCombined B j).det := C5.combine_unit (C5.return_unit_all _ (C5.install_unit_all _ _)) (C5.lll_unit _)
  have au : IsUnit A.det := C5.combine_unit (prefix_unit B j) (C5.embed_unit 0 (by omega : 0+r≤d) _ zu)
  have run := visitTidyIn w B A fp q p a.embedded (fp+96) l.1 l.2 high (by omega) (⟨⟨hp,Or.inl origin.le⟩,by omega⟩)
    (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega)) ad au mh dh (limMD.trans_le (fit.1)) pass
    (ops ▸ words.1) (peak ▸ words.2.1)
  dsimp only at run
  rw [ops,peak,((visitTidyOutput B hj).symm)] at run
  exact run
end

section
set_option maxHeartbeats 2400000
attribute [local irreducible] C5.conditionPrefix C5.lll C5.tidy C5.install C5.reverseDual
  visitLifted visitReturned visitCombined visitProjectedBasis visitInstalled

local macro "tail_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitTailWrites,visitProductWrites,lllWrites,projectWrites,
    parentFeeWrites,termWrites,ledgerChanges,numericalBank,RegisterBounds.holes,Face.bankArea,
    Finset.mem_sdiff,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at *
   omega))
local macro "tail_reads" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitTailArgs,visitTailResult,secondMeters,parentTermArgs,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append]
   slide_read_sources
   all_goals first
     | (apply (park_scalar ..).mpr; simp [visitProductWrites,lllWrites,projectWrites,parentFeeWrites,termWrites,ledgerChanges,numericalBank,RegisterBounds.holes,Face.bankArea,Nat.mul_assoc] <;> omega)
     | (apply (park_scalar ..).mpr; tail_bounds)
     | (apply park_plane; intro i lo hi; tail_bounds)))
set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· tail_reads); (· intro i hi; tail_bounds)))

theorem visitAfterInstall {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    Top.PRule w (code (seqs visitTailParts)) (visitTailWrites p B j)
      (visitTailArgs p B j) (visitTailResult p B j) (visitAfterInstallFee p B j) := by
  obtain ⟨origin,high,base,mh,dh,limMR,limRR,limDD,limMD⟩ := visitTailRoom p B hp ad hj w fit
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉,o₁₀⟩ := visitTailPlaneOrder p B j
  have cap : SizePass.limit (visitNode p B (j+1)) (d-j) (d-j) ≤ LLL.limit (visitNode p B (j+1)) (d-j) (d-j) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase; omega
  have floor : firstScratch (p+2*m*d) d=p+2*m*d+96+2*(d*d) := rfl
  change Top.PRule w (seqs [code (SlideMatrices.returnDual 55 22 23),code (SlideMatrices.applyChange 0 55 19 23 24),
    code secondFeeText,code (SlideMatrices.lll 0 55 24 25),code (SlideMatrices.combine 55 23 25 26),
    code (SlideMatrices.embedCombine 1 10 40 55 26 27),code (SlideMatrices.tidy 0 1 2 27 10)]) _ _ _ _
  apply Top.beginP
  adv (visitActualReturn p B hp ad hj w fit)
  adv (visitActualLift p B hp ad hj w fit)
  adv (visitSecondFeeIn p B hp ad hj w fit)
  adv (visitActualLLL p B hp ad hj w fit)
  adv (visitActualCombine p B hp ad hj w fit)
  adv (visitActualEmbed p B hp ad hj w fit)
  adv (visitActualTidy p B hp ad hj w fit)
  exact Top.finishP (by tail_reads)
end

theorem visitTailFrame {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) : visitTailWrites p B j ⊆ visitArea p B := by
  let fp := p+2*m*d
  obtain ⟨a,b,c,d',e,f',g',h,i',k,after⟩ := visitTailPlaneOrder p B j
  have cap := reserve_frontier_room p B ad hp (j := j+1) (by omega)
  have floor : firstScratch fp d≤visitNode p B j := (visitLayouts_ok B fp j hj.le).cursor
  have fs : fp+96≤firstScratch fp d := Nat.le_add_right ..
  intro i hit
  change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  change i∈numericalBank ∪ {fp+12,fp+13,fp+42,fp+43,fp+44,fp+48,fp+49,fp+50} ∪
    Finset.Ico (visitNode p B (j+1)) (reserveTop p B) ∪
    Finset.Ico (visitPlanesAt p B j).returned (visitPlanesAt p B j).stop ∪ Finset.Ico (fp+96) (firstScratch fp d) at hit
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hit ⊢
  rcases hit with (((hit|hit)|hit)|hit)|hit
  · exact Or.inl (Finset.mem_sdiff.mp hit).1
  all_goals exact Or.inr ⟨by omega,by omega⟩

def visitInstallCall := SlideCalls.invoke SlideProgram.install [(0,0),(1,55),(2,20),(4,21),(10,22)]

def VisitInstallTransaction {m d} (w : Window) (p : ℕ) (B : Mat m d) (j : ℕ) :=
  Top.PFrag w (code visitInstallCall) (visitArea p B) (VisitInstallInput w p B j)
    (visitTailInput p B j) (visitInstallAllowance B j)

theorem visitNumerical {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (install : VisitInstallTransaction w p B j) :
    let q := visitNode p B (j+1)
    let t := SlideInstall.bufferStart (q+96) m (d-j)
    Kern3.requiredTop t (visitInstallTail B j) ≤ w.hi → Kern3.requiredTop q (visitLifted B j) ≤ w.hi →
    (d-j=1 → Kern3.BankArrayRule w t (visitInstallTail B j)) →
    ∀ u, VisitInstallInput w p B j u → ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧ SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v := by
  intro q t _ _ _ u input
  obtain ⟨z,i,first,fi,fr,installed⟩ := install u input
  obtain ⟨v,k,rest,fk,frame,returned⟩ := visitAfterInstall p B hp ad hj w fit z installed.1
  have cost := (Nat.add_le_add_left (Nat.add_le_add fi fk) (bookedVisitFee p B j)).trans (visitNumericalFee p B ad hj)
  exact ⟨v,i+k,first.seq rest,cost,fr.trans (frame.mono (visitTailFrame p B hp ad hj)),
    visitTailExit p B hp ad hj installed returned frame⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
