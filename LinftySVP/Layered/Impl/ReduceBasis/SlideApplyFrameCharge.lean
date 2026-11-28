import LinftySVP.Layered.Impl.ReduceBasis.SlideApplyCharge
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPlaneFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)

theorem advancePaidList {xs t D E inputs results j Q n k} (f : PaidRule (seqs xs) D inputs results n)
    (read : Journal.Reads j inputs) (inc : D⊆E) (tail : Paid t E (Journal.At (j.write D results)) Q k) :
    Paid (SlideLink.before xs t) E j.At Q (n+k) :=
  SlideLink.paid xs t (SlideInstall.keepPaid f inc (fun _ h => Journal.read h read)
    (fun _ _ h fr out => Journal.record h fr out)) tail

theorem paidKernel {m d} (B : Mat m d) (U : Change d) (fp ms ds ps p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (seqs [SlideWorkspace.layout ms ds ps,SlideApply.code]) (LLL.owned p m d)
      (params fp ms ds ps m d p++[basis p B,change (LLL.uBase p m d) U])
      [basis (SizePass.baseR p m d) (C5.applyChange B U)]
      (38+(SlideApply.productFee m d (width B+width (intMatrixRat U))+0)) := by
  let data := [basis p B,change (LLL.uBase p m d) U]
  have room := numericalRoom p m d
  have safe : Safe SlideDescriptors.bank data := by
    simp only [data,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro _ _ _ <;> simp [SlideDescriptors.bank] <;> omega
  have placed := SlideStraightCost.paid (SlideDescriptors.layout fp ms ds ps m d p hf)
    (show SlideStraightCost.price (SlideWorkspace.layout ms ds ps)=some 38 from rfl)
  let src := params fp ms ds ps m d p++data
  let P (u : Memory) := SlideDescriptors.Described p m d u ∧ SlideMemory.Known data u
  have go : Paid (SlideWorkspace.layout ms ds ps) (LLL.owned p m d) (SlideMemory.Known src) P 38 := by
    apply SlideInstall.keepPaid placed (by intro i hi; simp [LLL.owned,SlideDescriptors.bank] at *; omega)
      (fun u h => params_ok.mp ((known_append _ _ u).mp h).1)
    exact fun u v h fr got => ⟨got,transport safe fr ((known_append _ _ _).mp h).2⟩
  have sub := (SlideApply.densePaid hp B U).widen (P' := P) (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun _ h => show SlideMemory.Known [basis (SizePass.baseR p m d) (C5.applyChange B U)] _ from ⟨h,trivial⟩) le_rfl
  exact go.seq (sub.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))

def applyFee (m d W : ℕ) := 38+(3+(3+(SlideFrameCopy.copyFee (2*(m*d))+(SlideFrameCopy.copyFee (2*(d*d))+
  ((38+(SlideApply.productFee m d W+0))+(SlideFrameCopy.copyFee (2*(m*d))+0))))))

theorem paidApplyFrame {m d} (a : MatrixRoom m d) (ms ds bs us os : ℕ)
    (hm : ms<42) (hd : ds<42) (hb : bs<42) (hu : us<42) (ho : os<42)
    (B : Mat m d) (U : Change d) :
    PaidRule (SlideMatrices.applyChange ms ds bs us os) (applyArea a) (applyInputs a ms ds bs us os B U)
      [basis a.out (applyChange B U)] (applyFee m d (width B+width (intMatrixRat U))) := by
  have hf := a.high
  have fpEnd := a.frameEnd
  have bHigh := a.basisFrame.high
  have uHigh := a.changeFrame.high
  have outHigh := a.outFrame.high
  have bFrame := a.basisFrame.separated
  have uFrame := a.changeFrame.separated
  have bEnd := a.basisEnd
  have uEnd := a.changeEnd
  have oEnd := a.outEnd
  obtain ⟨pEnd,rEnd,auxEnd⟩ := numericalRoom a.p m d
  change a.fp+96 ≤ a.p at fpEnd
  change a.b+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.b at bFrame
  change a.u+2*(d*d) ≤ a.fp ∨ a.fp+96 ≤ a.u at uFrame
  let up := LLL.uBase a.p m d
  let rp := SizePass.baseR a.p m d
  let extent := LLL.limit a.p m d
  change a.p+2*(m*d) ≤ rp at pEnd
  change rp+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ extent at auxEnd
  apply startPaid
  slide_step advancePaid (SlideStraightCost.paid (applyLayout a.fp ms ds 11 m d a.p hf) (show SlideStraightCost.price (SlideWorkspace.layout ms ds 11)=some 38 from rfl))
  slide_step advancePaid (SlideStraightCost.paid (store a.fp 42 up 194 (by decide)) (ok := rfl))
  slide_step advancePaid (SlideStraightCost.paid (store a.fp 43 rp 173 (by decide)) (ok := rfl))
  slide_step advancePaid (paidCopyPlane B a.fp ms ds bs 11 a.b a.p hf bHigh (by omega) (by omega) (by omega) (by decide) (Or.inr bEnd))
  slide_step advancePaid (paidCopyPlane (SlideWire.changeGrid U) a.fp ds ds us 42 a.u up hf uHigh (by omega) (by omega)
    (by omega) (by decide) (Or.inr (by omega)))
  slide_step advancePaidList (paidKernel B U a.fp ms ds 11 a.p hf (by omega))
  slide_step advancePaid (paidCopyPlane (applyChange B U) a.fp ms ds 43 os rp a.out hf (by omega) outHigh (by omega)
    (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
