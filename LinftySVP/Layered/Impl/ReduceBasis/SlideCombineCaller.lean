import LinftySVP.Layered.Impl.ReduceBasis.SlideDualCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)

theorem combineFrame {d} (U V : Change d) (fp p up vp dst ds us vs os : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(d*d)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42) (hu : us<42) (hv : vs<42) (ho : os<42) :
    Rule (SlideMatrices.combine ds us vs os) (productArea fp p d dst)
      [reg 3 fp,field fp ds d,field fp us up,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U V)] := by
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
  apply beginRule
  slide_product_step advance (productLayout fp ds p d hf)
  slide_product_step advance (store fp 42 a 194 (by decide))
  slide_product_step advance (store fp 43 b 172 (by decide))
  slide_product_step advance (store fp 44 c 195 (by decide))
  slide_product_step advance (copyPlane (SlideWire.changeGrid U) fp ds ds us 42 up a hf uh (by omega) (by omega) (by omega) (by decide) (Or.inr (by omega)))
  have tr := transferSquare (SlideWire.changeGrid V) fp vp b ds vs 43 hf vh (by omega) (Or.inl (by omega))
  change Rule _ _ _ [basis b (intMatrixRat V)] at tr
  slide_product_step advance tr
  slide_product_step advanceList (productKernel U V fp ds p hf (by omega))
  slide_product_step advance (copyPlane (SlideWire.changeGrid (combine U V)) fp ds ds 44 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_product_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
