import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourBody
import LinftySVP.Layered.Impl.ReduceBasis.SlideSquareFeesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideGram Preprocessing FasterSVP.GDD26
open private SlideGram.preparedSquaresPaid SlideGram.copySquaresPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideSquareFeesV2
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

private theorem preparedSquaresP {m d W} (w : Window) (B : Mat m d) (fp p : ℕ) (hf : 257<fp) (hp : 257<p)
    (full : FullColRank B) (frame : fp+96≤p) (lim : LLL.limit p m d < w.hi)
    (wd : Kern.Widths m W (w.env 0).width) (gram : Kern.GramWidth B W) :
    Top.PRule w (seqs [SlideWorkspace.layout 0 1 11,Gram.code]) (Gram.owned p m d)
      (params fp 0 1 11 m d p++[basis p B]) [reg 166 (Gram.baseS p m d),basis (Gram.baseS p m d) (squareRow B)]
      (38+(Kern.gramSteps m d (SlideGramSize.gramWidth B)+0)) := by
  apply recoverPaid (SlideGram.preparedSquaresPaid B fp p hf hp full)
  have g : Gram.limit p m d ≤ w.hi := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at lim
    omega
  have raw := g
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at raw
  let h := Gram.headers p m d
  let l := Gram.layout p m d hp
  have head : Kern.HeadOK w.hi h := by
    intro i z hit
    change Gram.headers p m d i=some z at hit
    unfold Gram.headers at hit
    split at hit <;> simp only [Option.some.injEq,reduceCtorEq] at hit <;> subst z <;>
      refine ⟨_,rfl,?_⟩ <;> (try simp only [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]) <;> omega
  have env : Kern.Env w.hi (w.env 0).width l h :=
    ⟨head,fun key => by have hk := @Gram.limitKey p m d hp key; dsimp only [l]; omega,by omega,Kern.window_bits w⟩
  have table := Kern.tableB env wd (Gram.Static.initial p m d) B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ gram g (by omega) (by omega)
  intro u hu
  obtain ⟨par,data⟩ := (known_append _ _ _).mp hu
  obtain ⟨v,i,init,_,fr,desc⟩ := Kern.descP w fp m d p hf hp (by omega) lim.le u (params_ok.mp par)
  have kept : (basis p B).Holds v := by
    intro t; exact (fr (p+t.val) (by simp [SlideDescriptors.bank]; omega)).trans (data.1 t)
  have src := SlideGram.start hp B v h (by
    intro j z hit; apply desc j z
    fin_cases j <;> simp [h,Gram.headers] at hit <;> subst z <;> rfl) kept
  rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]] at src
  obtain ⟨last,k,go,_,_⟩ := table.run w le_rfl le_rfl v src
  exact ⟨last,i+(k+0),init.seq (go.seq (Steps.skip _ _))⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· gram_caller_reads); (· intro i h; gram_caller_bounds)))
theorem squaresFrameP {m d W} (w : Window) (B : Mat m d) (fp p bp dst bs os : ℕ) (hf : 257<fp)
    (frame : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*d)) (hb : bs<40) (ho : os<40)
    (full : FullColRank B) (lim : LLL.limit p m d < w.hi) (wd : Kern.Widths m W (w.env 0).width)
    (gram : Kern.GramWidth B W) (bw : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    ∃ fee, Top.PRule w (SlideMatrices.squares 0 1 bs os) (squaresArea fp p dst m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs bp,field fp os dst,field fp 11 p,basis bp B]
      [basis dst (squareRow B)] fee := by
  obtain ⟨⟨bh,bf⟩,be⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change dst+2*d ≤ fp ∨ fp+96 ≤ dst at df
  have gl : Gram.limit p m d < w.hi := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at lim; omega
  obtain ⟨ns,nt⟩ := SlideGram.extent p m d
  have un := gl
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at un
  have first := Kern.copyPlaneP' w B fp 0 1 bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be)
    (by omega) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) bw
  have sqW : ∀ i, bits (SlideWire.word (squareRow B) i) ≤ (w.env 0).width := by
    apply Top.wordBits
    intro _ j
    exact ⟨(gram.sq j).num.trans wd.le,(gram.sq j).den.trans wd.le⟩
  have copy := recoverPaid (SlideGram.copySquaresPaid B fp p dst os hf (by omega) dh de) (w := w) (by
    intro u hu
    let n := 2*(1*d)
    have len : d+d=n := by simp [n,two_mul]
    rw [len] at hu
    exact (InstallWindow.ofPFrag (Top.fromSlotsP w (SlideWire.word (squareRow B)) fp 48 42 os (Gram.baseS p m d) dst
      (by omega) hf (by omega) (by omega) (by omega) (by change n < w.hi; omega) (by omega) dh (by omega)
      (by omega) (Or.inl (by omega)) (by change Gram.baseS p m d+n ≤ w.hi; omega)
      (by change dst+n ≤ w.hi; omega) sqW)).safety u hu)
  eapply Exists.intro
  apply Top.beginP
  adv first
  apply Top.advanceListP (ts := [SlideWorkspace.layout 0 1 11,Gram.code]) (preparedSquaresP w B fp p hf (by omega) full frame lim wd gram)
  · gram_caller_reads
  · intro i h; gram_caller_bounds
  adv (Top.storeP w fp 42 (Gram.baseS p m d) 166 (by decide) hf (by omega) (by omega))
  adv (Top.addSlotP w fp 48 1 1 d d hf (by omega) (by omega) (by omega) (by omega))
  adv copy
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
