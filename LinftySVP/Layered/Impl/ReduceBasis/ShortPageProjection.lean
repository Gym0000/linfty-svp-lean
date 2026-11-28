import LinftySVP.Layered.Impl.ReduceBasis.ShortPageNested
import LinftySVP.Layered.Impl.ReduceBasis.KernCopy

/-! The two actual shortVia projection programs in a prescribed window.
The history is retained by identifying the return with projectStage. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort

theorem numerical_offset {m d k hist N} (l : Layout m d k hist)
    (hm : m ≤ N) (hd : d ≤ N) (hk : k ≤ N) :
    LLL.limit l.work m d < l.work+100*(N+2)^2 ∧
      SlideBlock.limit l.work m d k < l.work+100*(N+2)^2 := by
  simp only [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,
    SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,
    Gram.baseV,Gram.baseS,Gram.baseG,SlideBlock.limit,SlideBlock.target]
  constructor <;> nlinarith

theorem numerical_in_page {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength (a.n-j.val))) fp high
    l.work+100*(a.n+2)^2 ≤ fp+page a.n a.S := by
  intro B l
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hn : a.n ≤ x := by dsimp [x]; omega
  have old := outer_offset reach j large fp high
  change l.work+96 ≤ fp+x^1900 at old
  have extra : 100*(a.n+2)^2 ≤ x^1900 := by c5_matrix_bound hx
  have both : x^1900+x^1900 ≤ x^1901 := by
    rw [show (1901 : ℕ)=1900+1 from rfl,pow_succ x 1900]
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left (x^1900) hx
  have exp : x^1901 ≤ x^2048 := Nat.pow_le_pow_right (by omega) (by decide)
  have base : x^2048 ≤ page a.n a.S :=
    (Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a.n))
  omega

theorem projectP {m d k hist} (w : Window) (l : Layout m d k hist)
    (B : Mat m d) (U : Change d) (WA WG : ℕ) (pos : 0 < d)
    (mh : m < w.hi) (dh : d < w.hi) (kh : k < w.hi) (twice : 2*k ≤ w.hi)
    (lll : LLL.limit l.work m d < w.hi) (blk : SlideBlock.limit l.work m d k < w.hi)
    (wb : ∀ i j, Rational.Width (B i j) WA)
    (wu : ∀ i j, Rational.Width (U i j : ℚ) WA)
    (wa : WA ≤ (w.env 0).width) (dot : 1+d*(2*WA+1) ≤ (w.env 0).width)
    (wc : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width)
    (wd : Kern.Widths m WG (w.env 0).width) (gs : Kern.GramWidth (applyChange B U) WG) :
    ∃ fee, Top.PRule w (seqs projectTexts) (projectArea l)
      (reg 3 l.fp :: sourceWords l B U)
      [basis l.cp (applyChange B U),basis l.hp (C5.block (applyChange B U) 0 k)] fee := by
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceP (Kern.applyFramePublic w l.multiply 2 18 19
    (by decide) (by decide) (by decide) B U WA pos wb wu wa dot wc lll mh dh)
  · short_project_reads l
  · exact Finset.subset_union_left
  apply Top.advanceP (Kern.blockFrameGram w (applyChange B U) l.fp l.work l.cp l.hp
    19 40 5 20 0 k WG l.high (by short_layout l)
    ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
    ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
    (by decide) (by decide) (by decide) (by decide) wd gs blk (by simpa using kh) twice mh dh)
  · short_project_reads l
  · exact Finset.subset_union_right
  exact Top.finishP (by short_project_reads l)

theorem project_history {m d k} (w : Window) (B : Mat m d)
    (l : Layout m d k (C5.slide (@exactMV) B k).calls) (x : Low)
    (run : ∃ fee, Top.PRule w (seqs projectTexts) (projectArea l)
      (reg 3 l.fp :: sourceWords l B (C5.slide (@exactMV) B k).out)
      [basis l.cp (transformed (@exactMV) B k),basis l.hp (projected (@exactMV) B k)] fee) :
    ∀ u, WithHistory l (live l x B (C5.slide (@exactMV) B k)) (C5.slide (@exactMV) B k).calls u →
      ∃ v n, Steps w (seqs projectTexts) u v n ∧ SameOutside (projectArea l) u v ∧
        WithHistory l (planes l (@exactMV) B++live l x B (C5.slide (@exactMV) B k))
          (C5.slide (@exactMV) B k).calls v := by
  obtain ⟨fee,path⟩ := run
  obtain ⟨budget,old⟩ := uniformPaid (projectStage (@exactMV) B l x)
  intro u hu
  have input : Known (reg 3 l.fp :: sourceWords l B (C5.slide (@exactMV) B k).out) u := by
    apply Journal.read (j := Journal.entry (live l x B (C5.slide (@exactMV) B k)))
      (fun _ hit => known_of_mem hu.1 hit)
    slide_read_sources
  obtain ⟨v,n,st,_,frame,_⟩ := path u input
  obtain ⟨z,_,ref,_,_,out⟩ := old budget.window budget.fits_window u hu
  obtain rfl : v=z := uniqueMemory st ref
  exact ⟨v,n,st,frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
