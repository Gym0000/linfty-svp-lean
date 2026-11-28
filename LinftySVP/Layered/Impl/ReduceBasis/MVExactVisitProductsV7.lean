import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitSquareKernelV7
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishEmbedFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)

def visitProductWrites (fp p d dst : ℕ) :=
  numericalBank ∪ {fp+42,fp+43,fp+44,fp+48} ∪ Finset.Ico p (LLL.limit p d d) ∪ Finset.Ico dst (dst+2*(d*d))

private theorem visitEmbedRegsIn (w : Window) {n} (d start : ℕ) (V : Change n) (src dst : ℕ)
    (hs : 257<src) (hd : 257<dst) (gap : src+2*(n*n)≤dst ∨ dst+2*(d*d)≤ src)
    (se : src+2*(n*n)<w.hi) (de : dst+2*(d*d)<w.hi) (st : start<w.hi) (nh : n<w.hi) (dh : d<w.hi)
    (wV : ∀ i j, bits (V i j)≤(w.env 0).width) (wE : ∀ i j, bits (embed (d := d) start V i j)≤(w.env 0).width) :
    Top.PRule w SlideMatrices.embedCode (SlidePlane.region dst d d)
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]
      [SlideMemory.basis dst (intMatrixRat (embed (d := d) start V))] (SlideEmbed.tableFee d) := by
  have paid := (SlideEmbed.paid (d := d) start V src dst hd).widen
    (P' := Known [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]) (by
      intro u pre
      simp only [known_cons,known_nil,and_true,reg,scalar_holds,change,basis_holds] at pre
      obtain ⟨r,c,b,o,s,n',words⟩ := pre
      exact ⟨r,c,b,o,s,n',hs,hd,gap,fun i j => (SlideWire.toPairs _ _ u words j i).num.trans (Rat.num_intCast _)⟩)
    (Q' := Known [SlideMemory.basis dst (intMatrixRat (embed (d := d) start V))])
    (fun u grid => ⟨SlideWire.fromPairs _ _ u grid,trivial⟩) le_rfl
  apply Kern2.paidP paid
  intro u h
  obtain ⟨v,k,st,_⟩ := InstallWindow.embedRegsP w start V src dst hs hd gap se de st nh dh wV wE u h
  exact ⟨v,k,st⟩

local macro "visit_product_bounds" : tactic => `(tactic|
  (simp only [visitProductWrites,LLL.owned,transposeWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    basicWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,
    SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideMatrices.row,SlideMatrices.col,show ctl=256 from rfl,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc,Finset.mem_sdiff] at * <;> omega))
local macro "visit_product_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; simp [transposeWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
    | (apply (park_scalar ..).mpr; visit_product_bounds)
    | (apply park_plane; intro i lo hi; visit_product_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· visit_product_reads); (· intro i h; visit_product_bounds)))
set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceListP $t; (· visit_product_reads); (· intro i h; visit_product_bounds)))
set_option hygiene false in local macro "square_head " vn:term:max : tactic => `(tactic| (
  have uh := u.high
  have vh := v.high
  have ue := u.ending
  have ve := v.ending
  have de := out.ending
  have vf : vp+2*($vn*$vn) ≤ fp ∨ fp+96 ≤ vp := v.separated
  have uf : up+2*(d*d) ≤ fp ∨ fp+96 ≤ up := u.separated
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ca : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  apply Top.beginP
  adv (visitSquareLayout w fp ds d p hf (by omega) (by omega) (by omega) dh (by omega) top.le)
  adv (write_parent_in w fp 42 a 194 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 43 b 172 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_parent_in w fp 44 c 195 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (gluePlane w (SlideWire.changeGrid U) fp ds ds us 42 up a hf uh (by omega) (by omega) (by omega) (by decide)
    (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by decide) dh dh (by omega) (by omega)
    (C5.Widths.change_plane_of_width U (wU.trans wW)))))
set_option hygiene false in local macro "square_tail " rhs:term:max wrhs:term:max : tactic => `(tactic| (
  adv₂ (visitSquareKernel w U $rhs fp ds p hf (by omega) (by omega) (by omega) dh (by omega) pos top.le
    (C5.Widths.entry_of_width _ wU) (C5.Widths.entry_of_width _ $wrhs) dot (C5.Widths.entry_of_width _ outW))
  adv (gluePlane w (SlideWire.changeGrid (combine U $rhs)) fp ds ds 44 os c dst hf (by omega) (out.high)
    (by omega) (by decide) (by omega) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by decide) (by omega)
    dh dh (by omega) (by omega) (C5.Widths.change_plane_of_width _ outW))
  exact Top.finishP (by visit_product_reads)))

set_option maxHeartbeats 2800000 in
theorem visitEmbedCombineIn (w : Window) {d n W} (U : Change d) (V : Change n) (fp p up vp dst ds us ss ls vs os start : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(n*n)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42 ∨ ds=55) (hu : us<42) (hs : ss<42) (hl : ls<42 ∨ ls=55) (hv : vs<42) (ho : os<42)
    (pos : 0<d) (dh : d<w.hi) (top : LLL.limit p d d<w.hi) (wU : width (intMatrixRat U)≤W)
    (wW : W≤(w.env 0).width) (dot : 1+d*(2*W+1)≤(w.env 0).width)
    (nh : n<w.hi) (st : start<w.hi) (wV : width (intMatrixRat V)≤(w.env 0).width)
    (wE : width (intMatrixRat (embed (d := d) start V))≤W)
    (outW : width (intMatrixRat (combine U (embed start V)))≤(w.env 0).width) :
    Top.PRule w (ConditionBank.code (SlideMatrices.embedCombine ds us ss ls vs os)) (visitProductWrites fp p d dst)
      [reg 14 fp,field fp ds d,field fp us up,field fp ss start,field fp ls n,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U (embed start V))] (embedFee d (width (intMatrixRat U)+width (intMatrixRat (embed (d := d) start V)))) := by
  square_head n
  adv (glueBasic w fp ds ds vs d d vp hf (by omega) (by omega) (by omega) (by omega) dh dh (by omega))
  adv (read_parent_in w fp ss start 167 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in w fp ls n 168 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in w fp 43 b 166 hf (by omega) (Top.bitsBelow (by omega)))
  adv (visitEmbedRegsIn w d start V vp b vh (by omega) (Or.inl (by omega)) (by omega) (by omega) st nh dh
    (C5.Widths.int_entry_word V wV) (C5.Widths.int_entry_word _ (wE.trans wW)))
  square_tail (embed (d := d) start V) wE

set_option maxHeartbeats 2800000 in
theorem visitCombineIn (w : Window) {d W} (U V : Change d) (fp p up vp dst ds us vs os : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p) (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(d*d)))
    (out : Buffer fp p dst (2*(d*d))) (hd : ds<42 ∨ ds=55) (hu : us<42) (hv : vs<42) (ho : os<42)
    (pos : 0<d) (dh : d<w.hi) (top : LLL.limit p d d<w.hi) (wU : width (intMatrixRat U)≤W)
    (wW : W≤(w.env 0).width) (dot : 1+d*(2*W+1)≤(w.env 0).width)
    (wV : width (intMatrixRat V)≤W) (outW : width (intMatrixRat (combine U V))≤(w.env 0).width) :
    Top.PRule w (ConditionBank.code (SlideMatrices.combine ds us vs os)) (visitProductWrites fp p d dst)
      [reg 14 fp,field fp ds d,field fp us up,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U V)] (combineFee d (width (intMatrixRat U)+width (intMatrixRat V))) := by
  square_head d
  have tr := visitTransposeIn w (SlideWire.changeGrid V) fp vp b ds vs 43 hf vh (by omega) (Or.inl (by omega))
    (by omega) (by omega) (by omega) (by decide) dh (by omega) (by omega)
    (fun i j => C5.Widths.entry_of_width (intMatrixRat V) (wV.trans wW) j i)
  change Top.PRule w _ _ _ [SlideMemory.basis b (intMatrixRat V)] (SlideTransfer.frameFee false d d) at tr
  adv tr
  square_tail V wV

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
