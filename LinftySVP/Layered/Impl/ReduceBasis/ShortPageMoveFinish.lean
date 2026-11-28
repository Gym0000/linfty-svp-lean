import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourRequest
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishCallers
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveSizes
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourKernWidths
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open private ShortPage.move_limits ShortPage.move_offset from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
open private C5.primal_unit_all C5.dualMove_unit_all C5.embed_unit C5.combine_unit from LinftySVP.Layered.Proofs.C5.Slide
open private KernDual.tidyRegsP from LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy
attribute [local irreducible] C5.moveAt C5.primal C5.dualMove C5.tidy C5.lll C5.exactMV C5.rounds

theorem cursor_room {a : Input} {fp p : ℕ} (w : Window) (fit : (Placements.pageBudget a fp 0).fits w)
    (offset : p ≤ fp+(a.n+a.S+2)^1901) : p+100*(a.n+2)^2 ≤ w.hi := by
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hn : a.n ≤ x := by dsimp [x]; omega
  have extent : 100*(a.n+2)^2 ≤ x^1901 := by c5_matrix_bound hx
  exact (nested_room_degree a.n a.S fp p _ 1901 (by decide) offset
    (extent.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^a.n)))).trans fit.1

theorem MoveSite.limits {c : TourRequest} (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    LLL.limit v.layout.work c.a.n c.d < w.hi ∧ LLL.limit v.layout.work c.d c.d < w.hi := by
  have dn : c.d≤c.a.n := Nat.sub_le ..
  have rn := (Nat.le_add_left v.r v.i).trans (v.inside.trans dn)
  let room := SlideArena.moveRoom (@exactMV) c.B v.U c.layout v.past v.i v.r v.dual v.hit
  have off := (ShortPage.move_offset c.layout v.past v.r v.dual room).trans
    (query_offset c.reach c.j c.large c.fp c.high v.past v.r v.dual rn room)
  have cap := cursor_room w fit off
  exact ⟨(ShortPage.move_limits (n := v.r) v.layout.work le_rfl dn rn).1.trans_le cap,
    (ShortPage.move_limits (n := v.r) v.layout.work dn dn rn).1.trans_le cap⟩

/-- Both finish texts at the actual move slots. The outer basis and the
destination can be below the frame while the intermediate product is above it. -/
theorem move_finish_page {c : TourRequest} (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let l := v.layout
    let t := SlideMove.subRun (@exactMV) v.block v.dual
    ∃ f, Top.PRule w (seqs SlideMove.finishTexts) (SlideMove.afterArea l) (SlideMove.after l c.B v.U v.i v.dual t)
      (SlideMove.exitWords l v.result) f := by
  intro l t
  let e := embed (d := c.d) v.i t.out
  let z := combine v.U e
  let out := C5.tidy c.B z
  let x := C5.Widths.scale c.a
  have hx : 2≤x := C5.Widths.two c.a
  have env := std_in_page fit
  have hm : c.a.n ≤ x := C5.Widths.dimension c.a
  have hd : c.d ≤ x := (Nat.sub_le ..).trans hm
  have rn : v.r ≤ c.d := (Nat.le_add_left ..).trans v.inside
  have rank := C5.Widths.projected_rank c.reach c.j
  have full := fullColRank_mul_intMatrix c.B rank v.U v.state.1
  have proj : FullColRank v.block := block_rank _ full _ _ v.inside
  have wb : width c.B ≤ x^311 := tourProjectedWidth c.reach c.j c.large
  obtain ⟨wc,wu⟩ := moveInputWidths c.reach c.j c.large c.k v.U v.state
  have blockW : width v.block ≤ x^427 := C5.Widths.block_power hx _ full hm hd wc _ _ v.inside
  have wt : width (intMatrixRat t.out) ≤ x^487 := subChange_power hx v.block proj (by have := v.two; omega) hm (rn.trans hd) blockW v.dual
  have we : width (intMatrixRat e) ≤ x^505 := C5.Widths.embed_power hx v.i t.out hd wt
  have wz : width (intMatrixRat z) ≤ x^529 := by
    simpa only [z,combine,intMatrixRat,Matrix.map_mul,show max 379 505+24=529 by decide] using C5.Widths.product_power hx (intMatrixRat v.U) (intMatrixRat e) hd hd hd wu we
  have wy : width (applyChange c.B z) ≤ x^553 := by
    simpa only [show max 311 529+24=553 by decide,C5.applyChange_eq] using C5.Widths.product_power hx c.B (intMatrixRat z) hm hd hd wb wz
  have outEq : v.result.out=out.out := by
    change (moveAt (@exactMV) c.B v.U v.i v.r v.dual).out=out.out
    rw [SlideMove.model]
  have wo : width (intMatrixRat out.out) ≤ x^385 := outEq ▸ moveOutputWidth c.reach c.j c.large c.k v.U v.i v.r v.dual
    v.inside (by have := v.two; omega) v.state
  have unit : IsUnit t.out.det := by
    change IsUnit (SlideMove.subRun (@exactMV) v.block v.dual).out.det
    cases v.dual <;> first | exact C5.primal_unit_all .. | exact C5.dualMove_unit_all ..
  have uz := C5.combine_unit v.state.1 (C5.embed_unit v.i v.inside _ unit)
  have D := tidyWidthsAtPage (e := 553) w fit c.B z (fullColRank_mul_intMatrix c.B rank z uz) hm hd (C5.Widths.raise hx wb (by decide))
    (C5.Widths.raise hx wz (by decide)) wy (C5.Widths.raise hx ((congrArg Run.out (SlideTidy.model c.B z)) ▸ wo) (by decide)) (by decide)
  obtain ⟨lim,limD⟩ := v.limits w fit
  obtain ⟨_,mw⟩ := c.page_geometry w fit
  have mh : c.a.n<w.hi := by omega
  have dh : c.d<w.hi := (Nat.sub_le ..).trans_lt mh
  have pos : 0<c.d := lt_of_lt_of_le (by decide : 0<64) c.large
  have hf : 257<l.fp := by move_layout l
  have fr : l.fp+96 ≤ l.work := by move_layout l
  let price := SlideMove.widthArg c.B (applyChange c.B v.U) v.block v.U
  let old := arithmeticFee price+t.localOps
  let pk := max price t.peak
  have eq := SlideMove.model (@exactMV) c.B v.U v.i v.r v.dual
  obtain ⟨bill,peak⟩ := c.run_words w fit
  have fees := (Nat.size_le_size v.ops).trans bill
  have peaks := (Nat.size_le_size v.peak).trans peak
  rw [(congrArg Run.localOps eq)] at fees
  rw [(congrArg Run.peak eq)] at peaks
  have limbs := KernDual.tidyRegsP w c.B z l.work (by move_layout l) rank uz pos lim.le mh.le D
  obtain ⟨_,em⟩ := embedMoveFrameP w v.U t.out l.fp l.work l.up l.vp l.wp v.i 3 6 7 20 21 (x^505)
    hf fr (by move_layout l) (by move_layout l) (by move_layout l) (Or.inl l.changeEnd) (Or.inr (by move_layout l))
    (Or.inr (by move_layout l)) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((Nat.le_add_right ..).trans_lt (v.inside.trans_lt dh)) (l.changeEnd.trans (by move_layout l))
    (show l.vp+2*(v.r*v.r) ≤ l.work by unfold SlideMove.Layout.work SlideMove.Layout.wp; omega)
    (show l.wp+2*(c.d*c.d) ≤ l.work from le_rfl)
    limD pos dh (rn.trans_lt dh) (C5.Widths.raise hx wu (by decide)) we ((C5.Widths.std (a := c.a) (k := 505) le_rfl (by decide)).trans env)
    ((C5.Widths.std (C5.Widths.dot_power hx hd (le_refl (x^505))) (by decide)).trans env)
    ((C5.Widths.std wt (by decide)).trans env) ((C5.Widths.std wz (by decide)).trans env)
  obtain ⟨_,td⟩ := tidyMoveFrameP w c.B z l.fp l.work l.bp l.wp l.dst 21 old pk hf fr l.basisHigh
    (by move_layout l) (by move_layout l) (Or.inl l.basisEnd) (Or.inr (by move_layout l)) (Or.inl l.resultEnd)
    (by decide) (by move_layout l) (by move_layout l) (by move_layout l) lim mh dh limbs
    (C5.Widths.plane_of_width _ ((C5.Widths.std wb (by decide)).trans env))
    (C5.Widths.change_plane_of_width _ ((C5.Widths.std wz (by decide)).trans env))
    (C5.Widths.change_plane_of_width _ ((C5.Widths.std wo (by decide)).trans env)) fees peaks
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceP em
  · move_num_reads l
  · exact Finset.subset_union_left
  apply Top.advanceP td
  · dsimp only [old,pk,price,z,e,t] at *; move_num_reads l
  · exact Finset.subset_union_right
  change Top.PFrag w .skip _ _ (Known (SlideMove.exitWords l (moveAt (@exactMV) c.B v.U v.i v.r v.dual))) _
  rw [eq]
  exact Top.finishP (by dsimp only [old,pk,price,out,z,e,t] at *; move_num_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
