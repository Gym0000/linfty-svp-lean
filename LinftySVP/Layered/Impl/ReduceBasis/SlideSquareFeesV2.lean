import LinftySVP.Layered.Impl.ReduceBasis.SlideDualFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFrameV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLInitialFundingV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26

theorem squaresPaid {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) (full : FullColRank B) :
    Paid Gram.code (Gram.owned p m d) (fun u => SlideDescriptors.Described p m d u ∧ (basis p B).Holds u)
      (SlideMemory.Known [reg 166 (Gram.baseS p m d),basis (Gram.baseS p m d) (squareRow B)])
      (Kern.gramSteps m d (SlideGramSize.gramWidth B)) := by
  let h := Gram.headers p m d
  let T := SlideLLL.headerTop h+Gram.limit p m d+m+d+257
  let W := SlideGramSize.gramWidth B
  let X := T.size+(1+m*(2*W+1))+(3*W+2)
  have nat : SlideLLL.NaturalHeaders h := by
    intro i z hz; fin_cases i <;> simp [h,Gram.headers] at hz <;> subst z <;> positivity
  have E := SlideLLL.gramBudget (m := m) (d := d) (T := T) (X := X) hp (fun _ => none) h nat
    (by dsimp only [T]; omega) (by dsimp only [T]; omega) (by dsimp only [T]; omega) (by dsimp only [X]; omega)
  have one : 1 ≤ W := by have p := Nat.one_le_pow 2 (C5.width B+2) (by omega); dsimp [W,SlideGramSize.gramWidth]; omega
  have wd : Kern.Widths m W X := by refine ⟨one,?_,?_,?_,?_⟩ <;> dsimp only [X]; all_goals omega
  obtain ⟨path,cap⟩ := Kern.tableB E wd (Gram.Static.initial p m d) B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (SlideGramSize.gramOperands B full) (by dsimp only [T]; omega) (by dsimp only [T]; omega) (by dsimp only [T]; omega)
  apply (SlideBudget.paid_iff (squares B p hp) _).mpr
  apply (SlideBudget.actual_le_iff (squares B p hp) _).mpr
  intro u pre w v j st
  have src := start hp B u h (by
    intro i z hit
    apply pre.1 i z
    fin_cases i <;> simp [h,Gram.headers] at hit <;> subst z <;> rfl) pre.2
  rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]] at src
  obtain ⟨_,_,other,bd,_,_⟩ := path.run path.budget.window u path.budget.fits_window src
  exact (SlideFuel.count_unique st other).le.trans (bd.trans cap.steps)

private theorem preparedSquaresPaid {m d} (B : Mat m d) (fp p : ℕ) (hf : 257<fp) (hp : 257<p) (full : FullColRank B) :
    PaidRule (seqs [SlideWorkspace.layout 0 1 11,Gram.code]) (Gram.owned p m d)
      (params fp 0 1 11 m d p++[basis p B]) [reg 166 (Gram.baseS p m d),basis (Gram.baseS p m d) (squareRow B)] (38+(Kern.gramSteps m d (SlideGramSize.gramWidth B)+0)) := by
  let needs := params fp 0 1 11 m d p++[basis p B]
  have hdr := (SlideDescriptors.layout fp 0 1 11 m d p hf).weaken
    (P' := SlideMemory.Known needs) (fun u h => params_ok.mp ((known_append _ _ u).mp h).1) (fun _ => id)
  apply Paid.seq (SlideInstall.keepPaid (SlideStraightCost.paid hdr (show SlideStraightCost.price (SlideWorkspace.layout 0 1 11)=some 38 from rfl)) (show SlideDescriptors.bank⊆Gram.owned p m d by
    intro i hi; gram_caller_bounds) (fun _ x => x) ?_)
  · exact (squaresPaid B p hp full).seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)
  · intro u v h fr got
    refine ⟨got,?_⟩
    intro i
    apply (fr _ ?_).trans (((known_append _ _ u).mp h).2.1 i)
    simp [SlideDescriptors.bank,SlideMemory.basis]; omega

private theorem copySquaresPaid {m d} (B : Mat m d) (fp p dst os : ℕ)
    (hf : 257<fp) (hp : 257<p) (hd : 257<dst) (ending : dst+2*d ≤ p) :
    PaidRule (SlideCopy.fromSlots 48 42 os) (SlideFrameCopy.external dst (2*d))
      [reg 3 fp,field fp 48 (d+d),field fp 42 (Gram.baseS p m d),field fp os dst,
        basis (Gram.baseS p m d) (squareRow B)] [basis dst (squareRow B)] (3+(3+(3+(SlideCopy.stepFee (2*d)+0)))) := by
  let src := Gram.baseS p m d
  let E := SlideFrameCopy.external dst (2*d)
  have high := (extent p m d).1
  have len : 2*(1*d)=2*d := by simp
  have transfer : PaidRule SlideCopy.code E [reg 161 (d+d),reg 164 src,reg 166 dst,basis src (squareRow B)]
      [basis dst (squareRow B)] (SlideCopy.stepFee (2*d)) := by
    rw [←len]
    apply SlideInstall.keepPaid (SlideCopy.paid (SlideWire.word (squareRow B)) src dst)
    · intro i mem
      simp only [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,SlideFrameCopy.external,E,ArrayKernel.Port.reg,
        Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at *; norm_num at * <;> omega
    · intro u h
      simp only [known_cons,known_nil,and_true,reg,scalar_holds,basis_holds] at h
      exact ⟨by rw [h.1]; simp [two_mul],h.2.1,h.2.2.1,by dsimp only [src]; omega,hd,Or.inl (by dsimp only [src]; omega),h.2.2.2⟩
    · intro _ _ _ _ out; exact ⟨out,trivial⟩
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (loadField fp 48 (d+d) 161 hf) (ok := rfl))
  · slide_read_sources
  · intro i mem; simp [E,SlideFrameCopy.external] at *; omega
  apply advancePaid (SlideStraightCost.paid (loadField fp 42 src 164 hf) (ok := rfl))
  · slide_read_sources
    all_goals apply (park_scalar ..).mpr <;> simp <;> omega
  · intro i mem; simp [E,SlideFrameCopy.external] at *; omega
  apply advancePaid (SlideStraightCost.paid (loadField fp os dst 166 hf) (ok := rfl))
  · slide_read_sources
    all_goals apply (park_scalar ..).mpr <;> simp <;> omega
  · intro i mem; simp [E,SlideFrameCopy.external] at *; omega
  apply advancePaid transfer
  · slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [src] at *; simp at * <;> omega
  · exact fun _ h => h
  exact finishPaid (by slide_read_sources)

def squaresFee {m d} (B : Mat m d) := SlideFrameCopy.copyFee (2*(m*d))+
  ((38+(Kern.gramSteps m d (SlideGramSize.gramWidth B)+0))+(3+(10+((3+(3+(3+(SlideCopy.stepFee (2*d)+0))))+0))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· gram_caller_reads); (· intro i hi; gram_caller_bounds)))
theorem squaresFramePaid {m d} (B : Mat m d) (fp p bp dst bs os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*d)) (full : FullColRank B) (bsOk : bs<40) (osOk : os<40) :
    PaidRule (SlideMatrices.squares 0 1 bs os) (squaresArea fp p dst m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs bp,field fp os dst,field fp 11 p,basis bp B]
      [basis dst (squareRow B)] (squaresFee B) := by
  have bh := src.high
  have be := src.ending
  have bf := src.separated
  have df := out.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change dst+2*d ≤ fp ∨ fp+96 ≤ dst at df
  obtain ⟨ns,nt⟩ := extent p m d
  apply startPaid
  stp advancePaid (paidCopyPlane B fp 0 1 bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  stp advancePaidList (preparedSquaresPaid B fp p hf (by omega) full)
  stp advancePaid (SlideStraightCost.paid (store fp 42 (Gram.baseS p m d) 166 (by decide)) (ok := rfl))
  stp advancePaid (SlideStraightCost.paid (addField fp 48 1 1 d d hf) (ok := rfl))
  stp advancePaid (copySquaresPaid B fp p dst os hf (by omega) out.high out.ending)
  exact finishPaid (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
