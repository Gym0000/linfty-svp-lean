import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallDense
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallRoom
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallMeter
import LinftySVP.Layered.Impl.ReduceBasis.Kern3ShortPage
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishTidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths SlidePlacedInstall
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded measureArg tailBasis finalChange)
open private ShortPage.fee_word from LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private KernDual.tidyRegsP from LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy
set_option maxHeartbeats 1800000

private theorem measure_power {c : TourRequest} (v : MoveSite c) :
    let arg := SlidePrimal.childArgs (@exactMV) v.operand
    measureArg arg ≤ (scale c.a)^605 := by
  intro arg
  let ws := installPowers v
  have hit : SlideHistory.record (@exactMV) v.operand ∈ c.hist := by
    obtain ⟨rest,eq⟩ := (v.recordPrefix)
    rw [←eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hx := two c.a
  exact raise hx (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx (tour_query_width c.reach c.j c.large _ hit) ws.coeff)
    ws.shifted) ws.tail) ws.completed) (by decide)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [p,cp,m,d] at *; placed_kernel_reads l); (· intro i h; dsimp only [p,cp,m,d] at *; placed_kernel_bounds l)))
theorem placedInstallRuns : PlacedInstallRuns := by
  intro c v g w fit
  let l := g.child
  let a := SlidePrimal.childArgs (@exactMV) v.operand
  let cp := l.base
  let p := l.work
  let m := c.a.n
  let d := v.r
  let B := a.basis
  let U := C5.completion a.coeff
  let A := SlideInstall.shifted a
  let T := tailBasis a
  let t := C5.lll T
  let Z := finalChange a
  let Y := applyChange B Z
  let z := C5.tidy B Z
  let n := measureArg a
  let x := scale c.a
  let rp := g.rp+5
  let wp := g.zp+d+2*(m*d)
  let cnt := v.past.length+1
  have hx : 2≤x := two c.a
  have env := std_in_page fit
  have pos : 0<d-1 := by have h : 2≤d := v.two; omega
  have dn : d ≤ m := (Nat.le_add_left ..).trans (v.inside.trans (Nat.sub_le ..))
  have hm : m≤x := dimension c.a
  have hd := dn.trans hm
  have hit : SlideHistory.record (@exactMV) v.operand ∈ c.hist := by
    obtain ⟨rest,eq⟩ := (v.recordPrefix); rw [←eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have wb : width B ≤ x^467 := tour_query_width c.reach c.j c.large _ hit
  have rank : FullColRank B := (short_queries_admissible c.reach c.j c.large _ (nested_query_mem v.recordPrefix)).independent
  have ws := installPowers v
  obtain ⟨lim,limD,limT,blk⟩ := install_room v w fit
  change LLL.limit p m d < w.hi at lim
  change LLL.limit p d d < w.hi at limD
  change LLL.limit p m (d-1)<w.hi at limT
  change SlideBlock.limit p m d (d-1)<w.hi at blk
  have raw := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at raw
  have top : l.work<w.hi := by change p<w.hi; omega
  have mh : m<w.hi := by omega
  have cap {e} (he : e≤1536) : x^e ≤ (w.env 0).width := (C5.Widths.std (a := c.a) (k := e) le_rfl he).trans env
  have completion : Completion.requiredWidth d (Completion.magnitude a.coeff) ≤ (w.env 0).width := by
    have b := Completion.magnitude_size_of_words a.coeff (Nat.one_le_pow _ _ (by omega : 1≤x))
      (fun i => (coeff_word _ i).trans ws.coeff)
    apply (C5.Widths.std (k := 522) _ (by decide)).trans env
    change 2*(Completion.magnitude a.coeff).size+(1+d*((Completion.magnitude a.coeff).size+1))+2 ≤ x^522
    calc
      _ ≤ 2*x^507+(1+x*(x^507+1))+2 := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have dense := placedDenseP w l a rp wp cnt top mh (by omega) completion
    (int_entry_word U (ws.completed.trans (cap (by decide))))
  have full := fullColRank_mul_intMatrix B rank U (C5.completion_unit_all _)
  have fy := fullColRank_mul_intMatrix B rank Z (InstallWindow.tidy_unit a (by omega))
  have applyU := Kern.applyFramePublic w l.product 2 20 21 (by decide) (by decide) (by decide) B U (x^523) (by omega)
    (entry_of_width B (raise hx wb (by decide))) (entry_of_width _ ws.completed) (cap (by decide))
    ((C5.Widths.std (dot_power hx hd (le_refl (x^523))) (by decide)).trans env)
    (entry_of_width _ (ws.shifted.trans (cap (by decide)))) lim mh (by omega)
  have gram := gram_widths_std A (show m≤c.a.n from le_rfl) dn (by decide : 547+56≤1536) ws.shifted
  have buffer (addr n : ℕ) (lo : l.base≤addr) (hi : addr+n≤l.work) : Buffer l.fp l.work addr n :=
    ⟨⟨by placed_install_bounds l,Or.inr lo⟩,hi⟩
  have project := Kern.blockFrameGram w A l.fp p (changedBasis cp d) (projectedBasis cp m d) 21 41 18 22 1 (d-1) _
    l.high (by dsimp only [p,m,d]; placed_install_bounds l) (buffer _ _ (by dsimp only [cp,m,d]; placed_install_bounds l)
      (by dsimp only [cp,m,d]; placed_install_bounds l)) (buffer _ _ (by dsimp only [cp,m,d]; placed_install_bounds l)
      (by dsimp only [cp,m,d]; placed_install_bounds l)) (by decide) (by decide) (by decide) (by decide)
      (Kern3.relaxWidths gram env) (gram_operands A full) blk (by omega) (by omega) mh (by omega)
  have meas := measure_power v
  have meter := placedMeterP w l a top mh (by omega) (meas.trans (cap (by decide)))
    ((ShortPage.fee_word (a := c.a) _ (raise hx meas (by decide))).trans env)
  obtain ⟨bill,pk⟩ := installLedger v w fit
  change (arithmeticFee n+t.localOps+z.localOps).size ≤ _ at bill
  change (max (max n t.peak) z.peak).size ≤ _ at pk
  have inner := lllAtPage w fit T (block_rank A full 1 (d-1) (by omega)) pos le_rfl ((Nat.sub_le ..).trans dn) ws.tail (by decide)
    (by dsimp only [p,m,d]; placed_install_bounds l) (Kern3.addressTop_of_pos pos limT.le)
  obtain ⟨_,lll⟩ := InstallWindow.lllFrameP w T l.fp p (projectedBasis cp m d) (tailChange cp m d) (arithmeticFee n) n
    l.high (by dsimp only [p,cp,m,d]; placed_install_bounds l) (by dsimp only [p,cp,m,d]; placed_install_bounds l)
    (by dsimp only [p,cp,m,d]; placed_install_bounds l) (by dsimp only [p,cp,m,d]; placed_install_bounds l) limT mh (by omega) inner
    (plane_of_width _ (ws.tail.trans (cap (by decide)))) (change_plane_of_width _ (ws.reduced.trans (cap (by decide))))
    ((Nat.size_le_size (Nat.le_add_right _ _)).trans bill) ((Nat.size_le_size (le_max_left _ _)).trans pk)
  obtain ⟨_,emb⟩ := InstallWindow.embedCombineFrameP w U t.out l.fp p (fullChange cp d) (tailChange cp m d) (embedded cp m d) (x^671)
    l.high (by dsimp only [cp,m,d]; placed_install_bounds l) (by dsimp only [cp,m,d]; placed_install_bounds l)
    (by dsimp only [cp,m,d]; placed_install_bounds l) (by dsimp only [p,cp,m,d]; placed_install_bounds l)
    (by dsimp only [p,cp,m,d]; placed_install_bounds l) (by dsimp only [p,cp,m,d]; placed_install_bounds l) limD (by omega) (by omega) (by omega)
    (raise hx ws.completed (by decide)) ws.embed (cap (by decide)) ((C5.Widths.std (dot_power hx hd (le_refl (x^671))) (by decide)).trans env)
    (ws.reduced.trans (cap (by decide))) (ws.product.trans (cap (by decide)))
  have updated : z.out=LLL.updated Y Z := by change (C5.tidy B Z).out=_; rw [SlideTidy.model]; rfl
  have D := tidyWidthsAtPage (e := 719) w fit B Z fy hm hd (raise hx wb (by decide))
    (raise hx ws.product (by decide)) ws.current (raise hx (updated ▸ ws.result) (by decide)) (by decide)
  have tidy := KernDual.tidyRegsP w B Z p (by dsimp only [p,m,d]; placed_install_bounds l) rank
    (InstallWindow.tidy_unit a (by omega)) (by omega) lim.le mh.le D
  obtain ⟨_,finish⟩ := tidyMoveFrameP w B Z l.fp p l.bp (embedded cp m d) l.dst 24 (arithmeticFee n+t.localOps) (max n t.peak)
    l.high (by dsimp only [p,m,d]; placed_install_bounds l) l.basisHigh (by dsimp only [cp,m,d]; placed_install_bounds l) l.outHigh
    (Or.inl l.basisEnd) (Or.inr (by dsimp only [cp,m,d]; placed_install_bounds l)) (Or.inl l.outEnd) (by decide)
    (by dsimp only [p,m,d]; placed_install_bounds l) (by dsimp only [cp,p,m,d]; placed_install_bounds l)
    (by dsimp only [p,m,d]; placed_install_bounds l) lim mh (by omega) tidy (plane_of_width _ (wb.trans (cap (by decide))))
    (change_plane_of_width _ (ws.product.trans (cap (by decide)))) (change_plane_of_width _ (ws.result.trans (cap (by decide)))) bill pk
  have numbers := SlideMemory.numericalRoom l.work c.a.n v.r
  have go : ∃ f, Top.PRule w SlideProgram.install (SlidePlacedInstall.area l) (inputs l a rp wp cnt) [] f := by
    eapply Exists.intro
    apply Top.beginP
    apply Top.advanceListP (ts := SlideInstall.denseTexts) dense
    · exact fun _ h => h
    · intro i h; dsimp only [m,d,p,cp] at *; placed_kernel_bounds l
    apply Top.advanceP applyU
    · placed_kernel_reads l
    · intro i h; dsimp only [p,cp,m,d] at *; placed_kernel_bounds l
    adv project
    apply Top.advanceP meter
    · dsimp only [p,cp,m,d] at *; placed_kernel_reads l
    · intro i h; dsimp only [m,d,p,cp] at *; placed_kernel_bounds l
    adv lll
    adv emb
    adv finish
    exact Top.finishP (by slide_read_sources)
  obtain ⟨_,run⟩ := go
  exact (InstallWindow.ofPFrag run).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
