import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeKernelFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)

def embedFee (d W : ℕ) := 38+(3+(3+(3+(SlideFrameCopy.copyFee (2*(d*d))+(9+(3+(3+(3+(SlideEmbed.tableFee d+((38+(SlideProduct.productFee d W+0))+(SlideFrameCopy.copyFee (2*(d*d))+(0))))))))))))
def combineFee (d W : ℕ) := 38+(3+(3+(3+(SlideFrameCopy.copyFee (2*(d*d))+(SlideTransfer.frameFee false d d+((38+(SlideProduct.productFee d W+0))+(SlideFrameCopy.copyFee (2*(d*d))+(0))))))))

theorem paidEmbedFrame {d n} (U : Change d) (V : Change n) (fp p up vp dst ds us ss ls vs os start : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(n*n)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42) (hu : us<42) (hs : ss<42) (hl : ls<42) (hv : vs<42) (ho : os<42) :
    PaidRule (SlideMatrices.embedCombine ds us ss ls vs os) (productArea fp p d dst)
      [reg 3 fp,field fp ds d,field fp us up,field fp ss start,field fp ls n,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U (embed start V))] (embedFee d (width (intMatrixRat U)+width (intMatrixRat (embed (d := d) start V)))) := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨vh,vf⟩,ve⟩ := v
  obtain ⟨⟨dh,-⟩,de⟩ := out
  change vp+2*(n*n) ≤ fp ∨ fp+96 ≤ vp at vf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ca : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  apply startPaid
  slide_product_step advancePaid (SlideStraightCost.paid (productLayout fp ds p d hf) (show SlideStraightCost.price (SlideWorkspace.layout ds ds 11)=some 38 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 42 a 194 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 42 194)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 43 b 172 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 43 172)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 44 c 195 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 44 195)=some 3 from rfl))
  slide_product_step advancePaid (paidCopyPlane (SlideWire.changeGrid U) fp ds ds us 42 up a hf uh (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)))
  slide_product_step advancePaid (SlideStraightCost.paid (basicRegs fp ds ds vs d d vp hf) (show SlideStraightCost.price (SlideWorkspace.basic ds ds vs)=some 9 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (loadField fp ss start 167 hf) (show SlideStraightCost.price (SlideWorkspace.get ss 167)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (loadField fp ls n 168 hf) (show SlideStraightCost.price (SlideWorkspace.get ls 168)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (loadField fp 43 b 166 hf) (show SlideStraightCost.price (SlideWorkspace.get 43 166)=some 3 from rfl))
  slide_product_step advancePaid (paidEmbedRegs d start V vp b vh (by omega) (Or.inl (by omega)))
  slide_product_step advancePaidList (paidProductKernel U (embed (d := d) start V) fp ds p hf (by omega))
  slide_product_step advancePaid (paidCopyPlane (SlideWire.changeGrid (combine U (embed start V))) fp ds ds 44 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_product_reads)

theorem paidCombineFrame {d} (U V : Change d) (fp p up vp dst ds us vs os : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(d*d)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42) (hu : us<42) (hv : vs<42) (ho : os<42) :
    PaidRule (SlideMatrices.combine ds us vs os) (productArea fp p d dst)
      [reg 3 fp,field fp ds d,field fp us up,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U V)] (combineFee d (width (intMatrixRat U)+width (intMatrixRat V))) := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨vh,vf⟩,ve⟩ := v
  obtain ⟨⟨dh,-⟩,de⟩ := out
  change vp+2*(d*d) ≤ fp ∨ fp+96 ≤ vp at vf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ca : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  apply startPaid
  slide_product_step advancePaid (SlideStraightCost.paid (productLayout fp ds p d hf) (show SlideStraightCost.price (SlideWorkspace.layout ds ds 11)=some 38 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 42 a 194 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 42 194)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 43 b 172 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 43 172)=some 3 from rfl))
  slide_product_step advancePaid (SlideStraightCost.paid (store fp 44 c 195 (by decide)) (show SlideStraightCost.price (SlideWorkspace.put 44 195)=some 3 from rfl))
  slide_product_step advancePaid (paidCopyPlane (SlideWire.changeGrid U) fp ds ds us 42 up a hf uh (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)))
  have tr := paidTransferSquare (SlideWire.changeGrid V) fp vp b ds vs 43 hf vh (by omega) (Or.inl (by omega))
  change PaidRule _ _ _ [basis b (intMatrixRat V)] (SlideTransfer.frameFee false d d) at tr
  slide_product_step advancePaid tr
  slide_product_step advancePaidList (paidProductKernel U V fp ds p hf (by omega))
  slide_product_step advancePaid (paidCopyPlane (SlideWire.changeGrid (combine U V)) fp ds ds 44 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishPaid (by slide_product_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
