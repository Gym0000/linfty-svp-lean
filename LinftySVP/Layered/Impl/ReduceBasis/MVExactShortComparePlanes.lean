import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCandidates

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideTour ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths
open private ShortPage.compareMeterP from LinftySVP.Layered.Impl.ReduceBasis.ShortPageCandidates
set_option maxHeartbeats 1000000

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· tour_candidate_reads l); (· intro j h; tour_candidate_bounds l)))
/-- Both products, both Gram-square planes, the arithmetic debit and the
selected change all execute at the caller's actual table placement. -/
theorem shortComparePlanes {m d W} (w : Window) (l : Tables m d) (B : Mat m d) (P Q : Change d)
    (i old pk : ℕ) (inside : i<d) (mh : m<w.hi) (dh : d<w.hi) (lim : LLL.limit l.work m d<w.hi)
    (rankP : FullColRank (applyChange B P)) (rankQ : FullColRank (applyChange B Q))
    (wb : width B ≤ W) (wp : width (intMatrixRat P) ≤ W) (wq : width (intMatrixRat Q) ≤ W)
    (wx : width (applyChange B P) ≤ W) (wy : width (applyChange B Q) ≤ W)
    (gwX : gramData (applyChange B P) ≤ W) (gwY : gramData (applyChange B Q) ≤ W)
    (wide : 1+(m+d+1)*(3*W+7) ≤ (w.env 0).width) (oldPk : pk.size ≤ (w.env 0).width)
    (bill : (old+arithmeticFee (width (applyChange B P)+width (applyChange B Q))).size ≤ (w.env 0).width) :
    ∃ f, Top.PRule w (seqs bodyTexts) (candidateArea l)
      (header l i++[SlideMemory.basis l.bp B,change l.p P,change l.q Q,field l.fp 12 old,field l.fp 13 pk]) [] f := by
  let X := applyChange B P
  let Y := applyChange B Q
  have cap := Nat.le_mul_of_pos_left (3*W+7) (by omega : 0 < m+d+1)
  have bound : W ≤ (w.env 0).width := by omega
  have dot : 1+d*(2*W+1) ≤ (w.env 0).width :=
    (Nat.add_le_add_left (Nat.mul_le_mul (by omega : d ≤ m+d+1) (by omega : 2*W+1 ≤ 3*W+7)) 1).trans wide
  have widths (C : Mat m d) (le : gramData C ≤ W) : Kern.Widths m (gramData C) (w.env 0).width :=
    ⟨by unfold gramData; omega, le.trans bound, by omega,
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega : m ≤ m+d+1) (by omega : 2*gramData C+1 ≤ 3*W+7)) 1).trans wide,
      by omega⟩
  have first := Kern.applyFramePublic w (l.product false) 2 19 21 (by decide) (by decide) (by decide) B P W
    (by omega) (entry_of_width B wb) (entry_of_width (intMatrixRat P) wp) bound dot
    (entry_of_width X (wx.trans bound)) lim mh dh
  have second := Kern.applyFramePublic w (l.product true) 2 20 22 (by decide) (by decide) (by decide) B Q W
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
  obtain ⟨_,sqX⟩ := squaresFrameP w X l.fp l.work l.x l.left 21 23 l.high (by tour_layout l)
    (buffer _ _ (by tour_layout l) (by tour_layout l)) (buffer _ _ (by tour_layout l) (by tour_layout l))
    (by decide) (by decide) rankP lim (widths X gwX) gx (plane_of_width X (wx.trans bound))
  obtain ⟨_,sqY⟩ := squaresFrameP w Y l.fp l.work l.y l.right 22 24 l.high (by tour_layout l)
    (buffer _ _ (by tour_layout l) (by tour_layout l)) (buffer _ _ (by tour_layout l) (by tour_layout l))
    (by decide) (by decide) rankQ lim (widths Y gwY) gy (plane_of_width Y (wy.trans bound))
  have tag := candidateSelectP w l i P Q X Y inside wtop dh (by omega : 2*W+4≤(w.env 0).width)
    (Kern.width_mono (gx.sq _) gwX) (Kern.width_mono (gy.sq _) gwY)
    (change_plane_of_width _ (wp.trans bound)) (change_plane_of_width _ (wq.trans bound))
  eapply Exists.intro
  apply Top.beginP
  adv first
  adv second
  adv (ShortPage.compareMeterP w l X Y old pk wtop mh dh
    (by change width (applyChange B P)+width (applyChange B Q) ≤ _; omega) oldPk bill)
  adv sqX
  adv sqY
  apply tag.weaken _ (fun _ _ _ _ _ => trivial) (by intro j h; tour_candidate_bounds l) le_rfl
  intro u h
  apply Journal.read h
  tour_candidate_reads l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
