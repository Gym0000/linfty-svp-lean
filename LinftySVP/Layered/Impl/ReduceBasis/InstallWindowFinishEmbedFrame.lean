import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishProduct
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishEmbed
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

/-! The complete embedCombine caller at the install frame slots. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (reg field change basis productArea)

/-- Copy between the install buffers above the live frame. Strict upper
bounds also cover empty source and destination planes. -/
theorem finishCopyP (w : Window) {m d} (B : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257 < fp)
    (fm : ms < 48) (fd : ds < 48) (fs : ss < 48) (ft : ts < 48)
    (srcLo : fp+96 ≤ src) (dstLo : fp+96 ≤ dst)
    (srcEnd : src+2*(m*d) < w.hi) (dstEnd : dst+2*(m*d) < w.hi)
    (apart : dst ≤ src ∨ src+2*(m*d) ≤ dst) (mh : m < w.hi) (dh : d < w.hi)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    Top.PRule w (SlideMatrices.copyMat ms ds ss ts) (SlideMemory.copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src B] [basis dst B]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) :=
  Kern.copyPlaneP' w B fp ms ds ss ts src dst hf (by omega) (by omega) (by omega)
    (by omega) (by omega) apart (by omega) (by omega) (by omega) (by omega) (by omega) mh dh
    srcEnd.le dstEnd.le (by omega) (by omega) wide

theorem bufferCopyP (w : Window) {m d} (B : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257 < fp)
    (fm : ms < 48) (fd : ds < 48) (fs : ss < 48) (ft : ts < 48)
    (srcLo : 257<src) (dstLo : 257<dst) (source : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src) (frame : fp+96 < w.hi)
    (srcEnd : src+2*(m*d) < w.hi) (dstEnd : dst+2*(m*d) < w.hi)
    (apart : dst ≤ src ∨ src+2*(m*d) ≤ dst) (mh : m < w.hi) (dh : d < w.hi)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    Top.PRule w (SlideMatrices.copyMat ms ds ss ts) (SlideMemory.copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src B] [basis dst B]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) :=
  Kern.copyPlaneP' w B fp ms ds ss ts src dst hf srcLo dstLo (by omega)
    (by omega) (by omega) apart (by omega) (by omega) (by omega) (by omega) (by omega) mh dh
    srcEnd.le dstEnd.le (by omega) (by omega) wide

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_product_reads); (· intro i h; slide_product_bounds)))
theorem _root_.LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage.embedMoveFrameP (w : Window) {d n} (U : Change d) (V : Change n) (fp p up vp dst start us ss ls vs os W : ℕ)
    (hf : 257 < fp) (frame : fp+96 ≤ p) (upHi : 257<up) (vpHi : 257<vp) (dstHi : 257<dst)
    (upLo : up+2*(d*d) ≤ fp ∨ fp+96 ≤ up) (vpLo : vp+2*(n*n) ≤ fp ∨ fp+96 ≤ vp)
    (dstLo : dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst)
    (hu : us<42) (hs : ss<42) (hl : ls<42) (hv : vs<42) (ho : os<42) (index : start<w.hi)
    (upEnd : up+2*(d*d) ≤ p) (vpEnd : vp+2*(n*n) ≤ p) (dstEnd : dst+2*(d*d) ≤ p)
    (lim : LLL.limit p d d < w.hi) (hd : 0 < d) (dh : d < w.hi) (nh : n < w.hi)
    (wu : width (intMatrixRat U) ≤ W) (we : width (intMatrixRat (embed (d := d) start V)) ≤ W)
    (wW : W ≤ (w.env 0).width) (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wv : width (intMatrixRat V) ≤ (w.env 0).width)
    (wo : width (intMatrixRat (combine U (embed start V))) ≤ (w.env 0).width) :
    ∃ fee, Top.PRule w (SlideMatrices.embedCombine 1 us ss ls vs os) (productArea fp p d dst)
      [reg 3 fp,field fp 1 d,field fp us up,field fp ss start,field fp ls n,field fp vs vp,field fp os dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U (embed start V))] fee := by
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by
    dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ce : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  have inCopy := bufferCopyP w (SlideWire.changeGrid U) fp 1 1 us 42 up a hf (by decide) (by decide)
    (by omega) (by decide) upHi (by omega) upLo (by omega) (by omega) (by omega) (Or.inr (by omega)) dh dh
    (Widths.change_plane_of_width U (wu.trans wW))
  let E := embed (d := d) start V
  have emb := embedRegsP (d := d) w start V vp b (by omega) (by omega) (Or.inl (by omega))
    (by omega) (by omega) (by omega) nh dh (Widths.int_entry_word V wv) (Widths.int_entry_word E (we.trans wW))
  have prod := productKernelP w U E fp 1 p W hf (by omega) (by omega) (by omega) dh (by omega) hd lim.le
    (Widths.entry_of_width _ wu) (Widths.entry_of_width _ we) dot (Widths.entry_of_width _ wo)
  have cp := bufferCopyP w (SlideWire.changeGrid (combine U E)) fp 1 1 44 os c dst hf (by decide) (by decide)
    (by decide) (by omega) (by omega) dstHi (Or.inr (by omega)) (by omega) (by omega) (by omega) (Or.inl (by omega)) dh dh
    (Widths.change_plane_of_width _ wo)
  eapply Exists.intro
  apply Top.beginP
  adv (productLayoutP w fp 1 d p hf (by omega) (by omega) (by omega) dh (by omega) lim.le)
  adv (Top.storeP w fp 42 a 194 (by decide) hf (by omega) (by omega))
  adv (Top.storeP w fp 43 b 172 (by decide) hf (by omega) (by omega))
  adv (Top.storeP w fp 44 c 195 (by decide) hf (by omega) (by omega))
  adv inCopy
  adv (basicLoadsP w fp 1 1 vs d d vp hf (by omega) (by omega) (by omega) dh dh (by omega))
  adv (Top.loadP w fp ss start 167 hf (by omega) (by omega))
  adv (Top.loadP w fp ls n 168 hf (by omega) nh)
  adv (Top.loadP w fp 43 b 166 hf (by omega) (by omega))
  adv emb
  apply Kern.advanceListP' prod
  · slide_product_reads
  · intro i h; slide_product_bounds
  adv cp
  exact Top.finishP (by slide_product_reads)

theorem embedCombineFrameP (w : Window) {d n} (U : Change d) (V : Change n) (fp p up vp dst W : ℕ)
    (hf : 257 < fp) (upLo : fp+96 ≤ up) (vpLo : fp+96 ≤ vp) (dstLo : fp+96 ≤ dst)
    (upEnd : up+2*(d*d) ≤ p) (vpEnd : vp+2*(n*n) ≤ p) (dstEnd : dst+2*(d*d) ≤ p)
    (lim : LLL.limit p d d < w.hi) (hd : 0 < d) (dh : d < w.hi) (nh : n < w.hi)
    (wu : width (intMatrixRat U) ≤ W) (we : width (intMatrixRat (embed (d := d) 1 V)) ≤ W)
    (wW : W ≤ (w.env 0).width) (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wv : width (intMatrixRat V) ≤ (w.env 0).width)
    (wo : width (intMatrixRat (combine U (embed 1 V))) ≤ (w.env 0).width) :
    ∃ fee, Top.PRule w (SlideMatrices.embedCombine 1 20 41 18 23 24) (productArea fp p d dst)
      [reg 3 fp,field fp 1 d,field fp 20 up,field fp 41 1,field fp 18 n,field fp 23 vp,field fp 24 dst,
        field fp 11 p,change up U,change vp V] [change dst (combine U (embed 1 V))] fee :=
  ShortPage.embedMoveFrameP w U V fp p up vp dst 1 20 41 18 23 24 W hf (by omega) (by omega) (by omega) (by omega)
    (Or.inr upLo) (Or.inr vpLo) (Or.inr dstLo) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    upEnd vpEnd dstEnd lim hd dh nh wu we wW dot wv wo

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
