import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLFrozenFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPlaneFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def wrapperFee (m d : ℕ) := SlideFrameCopy.copyFee (2*(m*d))+27+SlideFrameCopy.copyFee (2*(d*d))

theorem raw {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let r := C5.lll B
    PaidRule LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] (arraySteps hp B) := by
  intro r
  let src := [reg 160 m,reg 161 d,reg 164 p,basis p B]
  have entry (u : Memory) (h : SlideMemory.Known src u) :
      Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.bare B).grid) u := by
    apply SlideArray.entry (LLL.layout p m d hp (fun _ => none)) _ _ u
      (SlideArray.heads u ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1))
    intro k q hit
    rcases k with (k|k)|k
    · cases k with
      | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs _ _ _ h.2.2.2.1 i j
      | _ => contradiction
    · cases k <;> simp [LLL.bare,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
    · cases k <;> contradiction
  exact paidResult ((arrayPaid hp B).widen entry (fun _ h => h) le_rfl) (lllRegs B p hp)

theorem frame {m d} (B : Mat m d) (fp p src dst ms ds bs os old pk : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : Buffer fp p src (2*(m*d))) (toU : Buffer fp p dst (2*(d*d)))
    (hm : ms<12) (hd : ds<42) (hd₀ : ds≠12) (hd₁ : ds≠13)
    (hb : bs<42) (ho : os<42) (ho₀ : os≠12) (ho₁ : os≠13) :
    let r := C5.lll B
    PaidRule (SlideMatrices.lll ms ds bs os) (lllArea fp p m d dst)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs src,field fp os dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis src B]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] (arraySteps (show 257<p by omega) B+wrapperFee m d) := by
  intro r
  obtain ⟨⟨sh,sf⟩,se⟩ := fromB
  obtain ⟨⟨dh,df⟩,de⟩ := toU
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at df
  let up := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ LLL.limit p m d at uEnd
  have hp : 257<p := by omega
  rw [show arraySteps hp B+wrapperFee m d=SlideFrameCopy.copyFee (2*(m*d))+
    (9+(arraySteps hp B+(3+(15+(SlideFrameCopy.copyFee (2*(d*d))+0))))) by unfold wrapperFee; omega]
  apply startPaid
  slide_lll_step advancePaid (paidCopyPlane B fp ms ds bs 11 src p hf sh (by omega) (by omega) (by omega) (by decide) (Or.inr se))
  slide_lll_step advancePaid (SlideStraightCost.paid (basicRegs fp ms ds 11 m d p hf) (show SlideStraightCost.price (SlideWorkspace.basic ms ds 11)=some 9 from rfl))
  slide_lll_step advancePaid (raw B p hp)
  slide_lll_step advancePaid (SlideStraightCost.paid (store fp 42 up 194 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 42 194)=some 3 from rfl))
  slide_lll_step advancePaid (SlideStraightCost.paid (ledgerRule fp old pk r.localOps r.peak hf) (show SlideStraightCost.price (SlideWorkspace.collect 12 13)=some 15 from rfl))
  slide_lll_step advancePaid (paidCopyPlane (SlideWire.changeGrid r.out) fp ds ds 42 os up dst hf (by omega) dh (by omega)
    (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_lll_reads)

theorem wrapper_eq (m d : ℕ) : wrapperFee m d=77+20*(m*d)+20*(d*d) := by
  simp [wrapperFee,SlideFrameCopy.copyFee]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
