import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCandidateSelect
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourSquares
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideTour Preprocessing FasterSVP.GDD26
open C5.Widths
open private ShortPage.matrixFits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveProject
open private ShortPage.move_limits ShortPage.move_offset from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
open private C5.SlideState C5.SlideState.mono C5.move_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide
set_option maxHeartbeats 1400000

private theorem compareMeterP {m d} (w : Window) (l : Tables m d) (X Y : Mat m d) (old pk : ℕ) (room : l.work<w.hi)
    (mh : m<w.hi) (dh : d<w.hi) (sw : width X+width Y ≤ (w.env 0).width)
    (wp : pk.size ≤ (w.env 0).width) (bill : (old+arithmeticFee (width X+width Y)).size ≤ (w.env 0).width) :
    let xs := compareMeters l X Y
    Top.PRule w compareDebit (feeWrites l.fp) ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee (width X+width Y)),field l.fp 13 (max pk (width X+width Y))] (meterFee l X Y) := by
  intro xs
  have eq : (xs.map Meter.amount).sum=width X+width Y := by simp [xs,compareMeters,Meter.amount]
  have fits : ∀ a∈xs, InstallWindow.MeterFits w l.fp a := by
    intro a ha; simp only [xs,compareMeters,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · apply ShortPage.matrixFits w _ ((Nat.le_add_right ..).trans sw) <;> tour_layout l
    · apply ShortPage.matrixFits w _ ((Nat.le_add_left ..).trans sw) <;> tour_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,compareMeters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; tour_layout l
  have rule := meterFeeP w xs l.fp old pk l.high (by tour_layout l) fits safe
    (by rw [eq]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans sw) wp (eq ▸ bill)
  rw [eq] at rule; exact rule

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· tour_candidate_reads l); (· intro j h; tour_candidate_bounds l)))
private theorem comparePlanes {m d} {a : Input} (w : Window) (l : Tables m d) (B : Mat m d) (P Q : Change d)
    (i old pk : ℕ) (inside : i<d) (mh : m<w.hi) (dh : d<w.hi) (mn : m≤a.n) (dn : d≤a.n)
    (lim : LLL.limit l.work m d<w.hi) (rankP : FullColRank (applyChange B P)) (rankQ : FullColRank (applyChange B Q))
    (wide : stdWidth a ≤ (w.env 0).width) (wb : width B ≤ (scale a)^379)
    (wp : width (intMatrixRat P) ≤ (scale a)^379) (wq : width (intMatrixRat Q) ≤ (scale a)^379)
    (wx : width (applyChange B P) ≤ (scale a)^379) (wy : width (applyChange B Q) ≤ (scale a)^379)
    (oldPk : pk.size ≤ (w.env 0).width)
    (bill : (old+arithmeticFee (width (applyChange B P)+width (applyChange B Q))).size ≤ (w.env 0).width) :
    ∃ f, Top.PRule w (seqs bodyTexts) (candidateArea l)
      (header l i++[basis l.bp B,change l.p P,change l.q Q,field l.fp 12 old,field l.fp 13 pk]) [] f := by
  let X := applyChange B P
  let Y := applyChange B Q
  let x := scale a
  have hx : 2≤x := two a
  have dd := dn.trans (dimension a)
  have mm := mn.trans (dimension a)
  have bound : x^379 ≤ (w.env 0).width := (C5.Widths.std (a := a) le_rfl (by decide : 379≤1536)).trans wide
  have dot := (C5.Widths.std (dot_power hx dd (le_refl (x^379))) (by decide)).trans wide
  have first := Kern.applyFramePublic w (l.product false) 2 19 21 (by decide) (by decide) (by decide) B P (x^379)
    (by omega) (entry_of_width B wb) (entry_of_width (intMatrixRat P) wp) bound dot
    (entry_of_width X (wx.trans bound)) lim mh dh
  have second := Kern.applyFramePublic w (l.product true) 2 20 22 (by decide) (by decide) (by decide) B Q (x^379)
    (by omega) (entry_of_width B wb) (entry_of_width (intMatrixRat Q) wq) bound dot
    (entry_of_width Y (wy.trans bound)) lim mh dh
  have raw := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at raw
  obtain ⟨beginAt,endAt⟩ := SlideGram.extent l.work m d
  have wtop : l.work<w.hi := by unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at raw; omega
  have buffer (p n : ℕ) (lo : l.fp+96≤p) (endp : p+n≤l.work) : Buffer l.fp l.work p n :=
    ⟨⟨by have := l.high; omega,Or.inr lo⟩,endp⟩
  have gx := gram_operands X rankP
  have gy := gram_operands Y rankQ
  have sx := Kern3.relaxWidths (gram_widths_std X mn dn (by decide : 379+56≤1536) wx) wide
  have sy := Kern3.relaxWidths (gram_widths_std Y mn dn (by decide : 379+56≤1536) wy) wide
  obtain ⟨_,sqX⟩ := squaresFrameP w X l.fp l.work l.x l.left 21 23 l.high (by tour_layout l)
    (buffer _ _ (by tour_layout l) (by tour_layout l)) (buffer _ _ (by tour_layout l) (by tour_layout l))
    (by decide) (by decide) rankP lim sx gx (plane_of_width X (wx.trans bound))
  obtain ⟨_,sqY⟩ := squaresFrameP w Y l.fp l.work l.y l.right 22 24 l.high (by tour_layout l)
    (buffer _ _ (by tour_layout l) (by tour_layout l)) (buffer _ _ (by tour_layout l) (by tour_layout l))
    (by decide) (by decide) rankQ lim sy gy (plane_of_width Y (wy.trans bound))
  have tag := candidateSelectP w l i P Q X Y inside wtop dh
    ((C5.Widths.std (a := a) (k := 425) (by change 2*x^419+4 ≤ x^425; c5_matrix_bound hx) (by decide)).trans wide)
    (Kern.width_mono (gx.sq _) (gram_data_power hx X mm dd wx)) (Kern.width_mono (gy.sq _) (gram_data_power hx Y mm dd wy))
    (change_plane_of_width _ (wp.trans bound)) (change_plane_of_width _ (wq.trans bound))
  eapply Exists.intro
  apply Top.beginP
  adv first
  adv second
  adv (compareMeterP w l X Y old pk wtop mh dh ((C5.Widths.std (C5.Widths.add hx wx wy) (by decide)).trans wide) oldPk bill)
  adv sqX
  adv sqY
  apply tag.weaken _ (fun _ _ _ _ _ => trivial) (by intro j h; tour_candidate_bounds l) le_rfl
  intro u h; apply Journal.read h; tour_candidate_reads l

theorem candidateRuns : CandidateRuns := by
  intro c f U z occ p q w fit u hu
  let l := c.layout
  let a := SlideArena.tables l
  let r := c.d-c.k
  have rank := projected_rank c.reach c.j
  obtain ⟨hq,hk,kd⟩ := block_range c.large
  change 2≤r at hq
  change r≤c.k at hk
  change c.k≤c.d at kd
  have inside : 1+r≤c.d := by dsimp only [r] at *; omega
  let b := 2*width c.B+(c.fuel-(f+1))*c.growth
  have sw : C5.SlideState c.B p.out (b+(c.d+2)*(2*c.d+1)) :=
    sweep_state _ c.B rank hq hk (mv_exact _) U (occ.height rank hq hk (mv_exact _))
  have active : C5.SlideState c.B q.out ((b+(c.d+2)*(2*c.d+1))+(2*c.d+1)) :=
    ⟨C5.moveAt_unit _ c.B p.out sw.1 inside true,C5.move_columns _ c.B rank p.out sw.1 sw.2 1 r inside
      (by omega) le_rfl (mv_exact _) true⟩
  have fuel : c.fuel-(f+1)+1≤c.fuel := by have := occ.remaining.1; omega
  have pad := Nat.mul_le_mul_right c.growth fuel
  rw [Nat.succ_mul] at pad
  have step : (c.d+2)*(2*c.d+1)+(2*c.d+1)=c.growth := by dsimp [TourRequest.growth]; ring
  have bounded : b+(c.d+2)*(2*c.d+1)+(2*c.d+1) ≤ c.height := by
    change 2*width c.B+(c.fuel-(f+1))*c.growth+_+_ ≤ 2*width c.B+c.fuel*c.growth
    omega
  obtain ⟨wx,wp⟩ := moveInputWidths c.reach c.j c.large c.k p.out (C5.SlideState.mono sw (by omega : b+(c.d+2)*(2*c.d+1)≤c.height))
  obtain ⟨wy,wq⟩ := moveInputWidths c.reach c.j c.large c.k q.out (C5.SlideState.mono active bounded)
  obtain ⟨log,ops,pk⟩ := occ.head
  rw [c.log_eq] at log
  let hist := z.calls++p.calls
  let rm := SlideTourFrame.room (@exactMV) c.B U l z.calls log
  have dn : c.d≤c.a.n := Nat.sub_le ..
  have hr : r≤c.a.n := (Nat.sub_le ..).trans dn
  have off := (ShortPage.move_offset l hist r true rm).trans (query_offset c.reach c.j c.large c.fp c.high hist r true hr rm)
  have here : a.work ≤ (SlideArena.moveLayout l hist r true rm).work := by
    simp only [a,SlideArena.moveLayout,SlideMove.Layout.work,SlideMove.Layout.wp,SlideMove.Layout.vp,SlideMove.Layout.ap,
      SlideMove.Layout.cp,ite_true,SlideArena.sweepFp]; omega
  have lim := (ShortPage.move_limits (n := r) a.work le_rfl dn hr).1.trans_le (cursor_room w fit (here.trans off))
  obtain ⟨_,dim⟩ := c.page_geometry w fit
  obtain ⟨bill,peak⟩ := c.run_words w fit
  rw [SlideTourFrame.model] at ops pk
  let cost := arithmeticFee (width (applyChange c.B p.out)+width (applyChange c.B q.out))
  change z.ops+(p.localOps+q.localOps+cost)≤c.run.localOps at ops
  change max z.peak (max (max p.peak q.peak) _)≤c.run.peak at pk
  obtain ⟨_,path⟩ := comparePlanes w a c.B p.out q.out r _ _ (show r<c.d by omega)
    (by omega) (dn.trans_lt (by omega)) le_rfl dn lim (fullColRank_mul_intMatrix _ rank _ sw.1)
    (fullColRank_mul_intMatrix _ rank _ active.1) (std_in_page fit) (raise (two c.a) (tourProjectedWidth c.reach c.j c.large) (by decide))
    wp wq wx wy ((Nat.size_le_size (by omega : max p.peak q.peak≤c.run.peak)).trans peak)
    ((Nat.size_le_size (by omega : p.localOps+q.localOps+cost≤c.run.localOps)).trans bill)
  apply (InstallWindow.ofPFrag path).safety u
  exact Journal.read (j := Journal.entry (SlideTourFrame.beforeCompare l c.B z.calls p q)) (fun _ hit => known_of_mem hu.1 hit)
    (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
