import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTailGeometryV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitProductsV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueStart
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublicKernelsV4
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat FullColRank)
open ConditionBank (code)
open RegisterBounds
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private lllFrameIn from LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueStart
open private C5.install_unit_all C5.return_unit_all C5.combine_unit C5.embed_unit from LinftySVP.Layered.Proofs.C5.Slide

section
set_option maxHeartbeats 2000000
local macro "tidy_bounds" : tactic => `(tactic|
  (simp only [lllWrites,numericalBank,RegisterBounds.holes,Face.bankArea,collectWrites,basicWrites,planeWrites,
    copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,LLL.owned,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,show ctl=256 from rfl] at * <;> omega))
local macro "tidy_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; tidy_bounds)
    | (apply park_plane; intro i lo hi; tidy_bounds)))
set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· tidy_reads); (· intro i h; tidy_bounds)))

theorem visitTidyIn (w : Window) {m d} (B : Mat m d) (U : Change d) (fp p bp up dst old pk : ℕ)
    (hf : 257 < fp) (fe : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d)))
    (arg : Buffer fp p up (2*(d*d))) (output : Buffer fp p dst (2*(d*d)))
    (ad : SlideOracleV2.Admissible B) (unit : IsUnit U.det)
    (mh : m<w.hi) (dim : d<w.hi) (top : LLL.limit p m d<w.hi)
    (pool : Kern4.passWords m d (SlideTidy.costArg B U)≤(w.env 0).width)
    (bill : (old+(C5.tidy B U).localOps).size≤(w.env 0).width)
    (peak : (max pk (C5.tidy B U).peak).size≤(w.env 0).width) :
    let s := C5.tidy B U
    Top.PRule w (code (SlideMatrices.tidy 0 1 2 27 10)) (lllWrites fp p m d dst)
      [reg 14 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 27 up,field fp 10 dst,
        field fp 11 p,field fp 12 old,field fp 13 pk,SlideMemory.basis bp B,SlideMemory.change up U]
      [SlideMemory.change dst s.out,field fp 12 (old+s.localOps),field fp 13 (max pk s.peak)] (tidyFrameFee B U) := by
  intro s
  have bh := src.high
  have uh := arg.high
  have be := src.ending
  have ue := arg.ending
  have de := output.ending
  have bf : bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp := src.separated
  have uf : up+2*(d*d) ≤ fp ∨ fp+96 ≤ up := arg.separated
  have df : dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst := output.separated
  let cp := LLL.uBase p m d
  obtain ⟨pe,re,le⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=cp at re
  change cp+2*(d*d) ≤ LLL.limit p m d at le
  have widths := Kern4.tidyWidths₂_linear B U (FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent U unit) pool
  have args := widths.total
  dsimp only [SlideTidy.costArg] at args
  have bWide := Kern.wordBits' B (w.env 0).width (fun i j =>
    let wh := C5.Widths.entry_of_width B (by omega : width B ≤ (w.env 0).width) i j
    ⟨wh.num,wh.den⟩)
  have uWide := C5.Widths.change_plane_of_width U (show width (intMatrixRat U)≤(w.env 0).width by omega)
  have oWide : ∀ i, bits (SlideWire.word (SlideWire.changeGrid s.out) i)≤(w.env 0).width := by
    apply C5.Widths.change_plane_of_width
    dsimp only [s]; rw [SlideTidy.model]; change width (intMatrixRat (LLL.updated (applyChange B U) U))≤_
    omega
  change Top.PRule w (seqs [code (SlideWorkspace.layout 0 1 11),writeParent 42 194,
    code (SlideMatrices.copyMat 0 1 2 11),code (SlideMatrices.copyMat 1 1 27 42),
    code (SlideWorkspace.basic 0 1 11),code SlideTidy.code,code (SlideWorkspace.collect 12 13),
    code (SlideMatrices.copyMat 1 1 42 10)]) _ _ _ _
  apply Top.beginP
  adv (glueLayout w fp 0 1 11 m d p hf (by omega) (by omega) (by decide) (by decide) (by decide) mh dim (by omega) top.le)
  adv (write_parent_in w fp 42 cp 194 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePlane w B fp 0 1 2 11 bp p hf bh (by omega) (by omega) (by decide) (by decide) (Or.inr be)
    (by omega) (by decide) (by decide) (by decide) (by decide) mh dim (by omega) (by omega) bWide)
  adv (gluePlane w (SlideWire.changeGrid U) fp 1 1 27 42 up cp hf uh
    (by omega) (by omega) (by decide) (by decide) (Or.inr (by omega))
    (by omega) (by decide) (by decide) (by decide) (by decide) dim dim (by omega) (by omega) uWide)
  adv (glueBasic w fp 0 1 11 m d p hf (by omega) (by decide) (by decide) (by decide) mh dim (by omega))
  apply Top.advanceP (raw_tidy_public w B U p (by omega) ad unit (Kern4.tidySafe₂ w B U p (by omega) ad.positive top.le mh.le widths))
  · unfold copiedOperands; tidy_reads
  · intro i h; tidy_bounds
  adv (glueCollect w fp old pk s.localOps s.peak hf (by omega) bill peak)
  adv (gluePlane w (SlideWire.changeGrid s.out) fp 1 1 42 10 cp dst hf
    (by omega) (output.high) (by omega) (by decide) (by decide) (Or.inl (by omega))
    (by omega) (by decide) (by decide) (by decide) (by decide) dim dim (by omega) (by omega) oWide)
  exact Top.finishP (by tidy_reads)
end

theorem visitTailRoom {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let r := d-j
    p+2*(m*d)=fp ∧ 257<fp ∧ fp+96+2*(d*d)≤visitNode p B j ∧ m<w.hi ∧ d<w.hi ∧
    LLL.limit q m r<reserveTop p B ∧ LLL.limit q r r<reserveTop p B ∧
    LLL.limit q d d<reserveTop p B ∧ LLL.limit q m d<reserveTop p B := by
  intro fp q r
  have h : fp+96+2*(d*d)≤visitNode p B j := (visitLayouts_ok B fp j hj.le).cursor
  have bound := visit_frame_room p B hp ad hj
  have top : reserveTop p B≤w.hi := fit.1
  have md := Nat.le_mul_of_pos_right m ad.positive
  have eq : p+2*(m*d)=fp := by dsimp only [fp]; ring
  have room {a b : ℕ} (ha : a≤ m+d) (hb : b≤ m+d) :=
    (visitKernelRoom p B hp ad hj (Or.inr (rfl : q=visitNode p B (j+1))) ha hb (Nat.zero_le _)).1
  exact ⟨eq,by omega,h,by omega,by omega,room (by omega) (by omega),room (by omega) (by omega),
    room (by omega) (by omega),room (by omega) (by omega)⟩

macro "visit_operand" : tactic => `(tactic|
  (dsimp only [visitOperandBits,visitReturned,visitInstalled,visitLifted,visitLastChange,visitCombined,visitProjectedBasis]
   omega))

set_option hygiene false in macro "visit_actual_setup" : tactic => `(tactic| (
  obtain ⟨origin,high,base,mh,dh,limMR,limRR,limDD,limMD⟩ := visitTailRoom p B hp ad hj w fit
  change p+2*(m*d)=fp at origin
  change 257<fp at high
  change fp+96+2*(d*d)≤visitNode p B j at base
  have rankRows : m*(d-j)=m*r := rfl
  have rankSquare : (d-j)*(d-j)=r*r := rfl
  have ord : TailPlaneOrder a (visitNode p B j) m d r q := visitTailPlaneOrder p B j
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉,o₁₀⟩ := ord
  have buf (x n : ℕ) (lo : fp+96≤x) (hi : x+n≤q) : Buffer fp q x n := ⟨⟨by omega,Or.inr lo⟩,hi⟩))

theorem visitOperandPool {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) {k : ℕ} (dim : k≤ m+d) :
    Kern.Widths k (visitOperandBits B j) (w.env 0).width := by
  have one : 1≤width B := by unfold C5.width; omega
  exact visitWordRoom ad hj fit dim (by dsimp only [visitOperandBits]; omega) le_rfl

theorem visitActualReturn {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let I := visitInstalled B j
    Top.PRule w (code (SlideMatrices.returnDual 55 22 23))
      (projectWrites fp q (SizePass.limit q r r) a.returned (2*(r*r)))
      [reg 14 fp,field fp 55 r,field fp 22 a.install,field fp 23 a.returned,field fp 11 q,change a.install I.out]
      [change a.returned (visitReturned B j)] (returnFee I.out) := by
  intro fp q a r I
  visit_actual_setup
  have vu : IsUnit I.out.det := C5.install_unit_all _ _
  have pass := visitTailPassWords B ad hj
  have wide := fit.2
  change reserveWords m d (width B)+_+2≤_ at wide
  have cost : Kern4.passWords r r (width (intMatrixRat I.out))≤(w.env 0).width := (Nat.le_add_right ..).trans (pass.trans (by omega))
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit I.out vu).ne_zero
  exact visitReturnDualIn w I.out fp q a.install a.returned high (by omega) (buf _ _ (by omega) (by omega))
    (buf _ _ (by omega) (by omega)) vu (by omega) (limRR.trans_le (fit.1)) (Kern4.dualWidths₂ _ rank cost)

theorem visitActualLift {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let P := visitProjectedBasis B j
    let X := visitReturned B j
    Top.PRule w (code (SlideMatrices.applyChange 0 55 19 23 24))
      (numericalBank ∪ {fp+42,fp+43,fp+48} ∪ Finset.Ico q (LLL.limit q m r) ∪ Finset.Ico a.lifted (a.lifted+2*(m*r)))
      [reg 14 fp,field fp 0 m,field fp 55 r,field fp 19 a.projected,field fp 23 a.returned,field fp 24 a.lifted,
        field fp 11 q,SlideMemory.basis a.projected P,change a.returned X]
      [SlideMemory.basis a.lifted (visitLifted B j)] (applyFee m r (width P+width (intMatrixRat X))) := by
  intro fp q a r P X
  visit_actual_setup
  let room : MatrixRoom m r := {
    fp := fp, b := a.projected, u := a.returned, out := a.lifted, p := q,
    high := high, frameEnd := by change fp+96≤q; omega,
    basisFrame := (buf _ _ (by omega) (by omega)).toApart,
    changeFrame := (buf _ _ (by omega) (by omega)).toApart,
    outFrame := (buf _ _ (by omega) (by omega)).toApart,
    basisEnd := by omega,changeEnd := by omega,outEnd := by omega }
  have pool := visitOperandPool p B hp ad hj w fit (show r≤ m+d by omega)
  have pw : width P≤visitOperandBits B j := by dsimp only [P]; visit_operand
  have xw : width (intMatrixRat X)≤visitOperandBits B j := by dsimp only [X]; visit_operand
  have yw : width (visitLifted B j)≤visitOperandBits B j := by visit_operand
  exact glueApply w room 55 19 23 24 P X (Or.inr rfl) (by decide) (by decide) (by decide)
    mh (by omega) (Nat.sub_pos_of_lt hj) (limMR.trans_le (fit.1)) (C5.Widths.entry_of_width _ pw) (C5.Widths.entry_of_width _ xw)
    pool.dot (C5.Widths.entry_of_width _ (yw.trans pool.le))

theorem visitActualLLL {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let q := visitNode p B (j+1)
    let a := visitPlanesAt p B j
    let r := d-j
    let Y := visitLifted B j
    let T := lll Y
    let l := visitSecondLedger B j
    let n := visitReductionLedger B j
    Top.PRule w (code (SlideMatrices.lll 0 55 24 25)) (lllWrites fp q m r a.reduced)
      [reg 14 fp,field fp 0 m,field fp 55 r,field fp 24 a.lifted,field fp 25 a.reduced,field fp 11 q,
        field fp 12 l.1,field fp 13 l.2,SlideMemory.basis a.lifted Y]
      [change a.reduced T.out,field fp 12 n.1,field fp 13 n.2] (T.work+SlideLLL.wrapperFee m r) := by
  intro fp q a r Y T l n
  visit_actual_setup
  have pool := visitOperandPool p B hp ad hj w fit (Nat.zero_le _)
  have y : width Y≤visitOperandBits B j := by dsimp only [Y]; visit_operand
  have t : width (intMatrixRat T.out)≤visitOperandBits B j := by dsimp only [T,Y]; visit_operand
  have words := visitLedgerWords ad hj fit
  have run := lllFrameIn w Y fp q a.lifted a.reduced 55 24 25 l.1 l.2 high (by omega)
    (buf _ _ (by omega) (by omega)) (buf _ _ (by omega) (by omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) mh (by omega) (limMR.trans_le (fit.1))
    (C5.Widths.plane_of_width Y (y.trans pool.le)) (C5.Widths.change_plane_of_width _ (t.trans pool.le))
    words.2.2.1 words.2.2.2.1 (fun u h => by obtain ⟨v,k,s,_⟩ := ((Kern4.reserveVisitLLL w p B ad hp fit hj).2) u h; exact ⟨v,k,s⟩)
  exact run.fee (Nat.add_le_add_right (SlideLLL.settled _ _ (SlideLLL.numerical _ Y (visit_lll_ranks B ad hj).2)) _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
