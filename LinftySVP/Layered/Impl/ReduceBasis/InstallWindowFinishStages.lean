import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishCallers
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishTidy

/-! The three install stages at their actual frame slots. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (reg field basis change)
open SlideInstall

def LLLStage (w : Window) {m d} (args : SlidePort.Args m d) (fp : ℕ) :=
  let cp := SlidePort.scratchBase fp args .install
  let p := finishBase args fp
  let src := projectedBasis cp m d
  let dst := tailChange cp m d
  let T := C5.lll (tailBasis args)
  ∃ fee, Top.PRule w (SlideMatrices.lll 0 18 22 23) (SlideMemory.lllArea fp p m (d-1) dst)
    [reg 3 fp,field fp 0 m,field fp 18 (d-1),field fp 22 src,field fp 23 dst,field fp 11 p,
      field fp 12 (arithmeticFee (measureArg args)),field fp 13 (measureArg args),basis src (tailBasis args)]
    [change dst T.out,field fp 12 (arithmeticFee (measureArg args)+T.localOps),field fp 13 (max (measureArg args) T.peak)] fee

def EmbedStage (w : Window) {m d} (args : SlidePort.Args m d) (fp : ℕ) :=
  let cp := SlidePort.scratchBase fp args .install
  let p := finishBase args fp
  let up := fullChange cp d
  let vp := tailChange cp m d
  let dst := embedded cp m d
  ∃ fee, Top.PRule w (SlideMatrices.embedCombine 1 20 41 18 23 24) (SlideMemory.productArea fp p d dst)
    [reg 3 fp,field fp 1 d,field fp 20 up,field fp 41 1,field fp 18 (d-1),field fp 23 vp,field fp 24 dst,
      field fp 11 p,change up (installed args),change vp (C5.lll (tailBasis args)).out]
    [change dst (finalChange args)] fee

def TidyStage (w : Window) {m d} (args : SlidePort.Args m d) (fp : ℕ) :=
  let p := finishBase args fp
  let up := embedded (SlidePort.scratchBase fp args .install) m d
  let bp := SlidePort.basisBase fp
  let dst := SlidePort.outputBase fp m d
  let T := C5.lll (tailBasis args)
  let old := arithmeticFee (measureArg args)+T.localOps
  let pk := max (measureArg args) T.peak
  let R := C5.tidy args.basis (finalChange args)
  ∃ fee, Top.PRule w (SlideMatrices.tidy 0 1 2 24 10) (SlideMemory.lllArea fp p m d dst)
    [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 24 up,field fp 10 dst,field fp 11 p,
      field fp 12 old,field fp 13 pk,basis bp args.basis,change up (finalChange args)]
    [change dst R.out,field fp 12 (old+R.localOps),field fp 13 (max pk R.peak)] fee

private def InBuffer (fp p atWord words : ℕ) : Prop := fp+96 ≤ atWord ∧ atWord+words ≤ p

private theorem buffers {m d} (args : SlidePort.Args m d) (fp : ℕ) :
    let cp := SlidePort.scratchBase fp args .install
    let p := finishBase args fp
    InBuffer fp p (SlidePort.basisBase fp) (2*(m*d)) ∧
    InBuffer fp p (SlidePort.outputBase fp m d) (2*(d*d)) ∧
    InBuffer fp p (fullChange cp d) (2*(d*d)) ∧
    InBuffer fp p (projectedBasis cp m d) (2*(m*(d-1))) ∧
    InBuffer fp p (tailChange cp m d) (2*((d-1)*(d-1))) ∧
    InBuffer fp p (embedded cp m d) (2*(d*d)) := by
  intro cp p
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom args fp
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  change embedded cp m d+2*(d*d)=p at ew
  unfold InBuffer
  omega

theorem lll_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hf : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w)
    (inner : TailRegs w (finishBase (roundArgs A j) fp) (tailBasis (roundArgs A j))) :
    LLLStage w (roundArgs A j) fp := by
  let args := roundArgs A j
  let cp := SlidePort.scratchBase fp args .install
  let d := a.n-j.val
  let T := C5.lll (tailBasis args)
  have geom := geometry a fp _ _ hf le_rfl (Nat.sub_le ..) w fit
  have lim : LLL.limit (finishBase args fp) a.n (d-1) < w.hi :=
    ((le_max_left ..).trans (le_max_right ..)).trans_lt geom.2.2.2.2
  obtain ⟨_,_,_,src,dst,_⟩ := buffers args fp
  have ledger := finish_ledger reach j
  have X := std_fit fit
  have widths := Widths.install_matrices reach j
  exact lllFrameP w (tailBasis args) fp (finishBase args fp) (projectedBasis cp a.n d) (tailChange cp a.n d)
    _ _ hf src.1 dst.1 src.2 dst.2 lim geom.2.1 (lt_of_le_of_lt (Nat.sub_le ..) geom.2.2.1) inner
    (Widths.plane_of_width _ ((Widths.std widths.tail (by decide)).trans X))
    (Widths.change_plane_of_width _ ((Widths.std widths.lllChange (by decide)).trans X))
    ((Nat.size_le_size (Nat.le_add_right (arithmeticFee (measureArg args)+T.localOps) _)).trans (ledger.1.trans X))
    ((Nat.size_le_size (le_max_left (max (measureArg args) T.peak) _)).trans (ledger.2.trans X))

theorem embed_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hf : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    EmbedStage w (roundArgs A j) fp := by
  let args := roundArgs A j
  let cp := SlidePort.scratchBase fp args .install
  let d := a.n-j.val
  have geom := geometry a fp _ _ hf le_rfl (Nat.sub_le ..) w fit
  have lim : LLL.limit (finishBase args fp) d d < w.hi :=
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans_lt geom.2.2.2.2
  obtain ⟨_,_,u,_,v,dst⟩ := buffers args fp
  have X := std_fit fit
  have ws := Widths.install_matrices reach j
  let W := (Widths.scale a)^666
  have dot := (Widths.std (Widths.dot_power (Widths.two a) ((Nat.sub_le a.n j.val).trans (Widths.dimension a)) (le_refl W)) (by decide)).trans X
  exact embedCombineFrameP w (installed args) (C5.lll (tailBasis args)).out fp (finishBase args fp)
    (fullChange cp d) (tailChange cp a.n d) (embedded cp a.n d) W hf u.1 v.1 dst.1 u.2 v.2 dst.2 lim
    (by omega) geom.2.2.1 (lt_of_le_of_lt (Nat.sub_le ..) geom.2.2.1)
    (Widths.raise (Widths.two a) ws.completion (by decide)) ws.embedded ((Widths.std (le_refl W) (by decide)).trans X)
    dot ((Widths.std ws.lllChange (by decide)).trans X) ((Widths.std ws.change (by decide)).trans X)

theorem tidy_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hf : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    TidyStage w (roundArgs A j) fp := by
  let args := roundArgs A j
  let cp := SlidePort.scratchBase fp args .install
  let d := a.n-j.val
  let p := finishBase args fp
  let U := finalChange args
  have geom := geometry a fp _ _ hf le_rfl (Nat.sub_le ..) w fit
  have lim : LLL.limit p a.n d < w.hi := (le_max_left ..).trans_lt geom.2.2.2.2
  obtain ⟨b,dst,_,_,_,u⟩ := buffers args fp
  have hp : 257 < p := by have h := b.1; have e := b.2; dsimp only [p]; omega
  have X := std_fit fit
  have safe := tidySafe_reachable reach j w p hp lim.le geom.2.1.le X
  have inner := tidyRegsP w args.basis U p hp (Widths.projected_rank reach j) (tidy_unit args (by omega)) safe
  have ledger := finish_ledger reach j
  have output := congrArg Run.out (install_model args)
  have out : width (intMatrixRat (C5.tidy args.basis U).out) ≤ stdWidth a := (output) ▸ (Widths.install_width_std reach j).1
  exact tidyFrameP w args.basis U fp p (SlidePort.basisBase fp) (embedded cp a.n d) (SlidePort.outputBase fp a.n d)
    _ _ hf b.1 u.1 dst.1 b.2 u.2 dst.2 lim geom.2.1 geom.2.2.1 inner
    (fun i => (Widths.projected_words_std reach j i).trans X)
    (Widths.change_plane_of_width _ ((Widths.std (Widths.install_matrices reach j).change (by decide)).trans X))
    (Widths.change_plane_of_width _ (out.trans X)) (ledger.1.trans X) (ledger.2.trans X)

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
