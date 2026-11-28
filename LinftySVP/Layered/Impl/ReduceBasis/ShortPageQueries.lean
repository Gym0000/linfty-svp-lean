import LinftySVP.Layered.Impl.ReduceBasis.ShortPageResources

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

/-- Child resources are measured against the original parent's endpoint.
This definition does not grant another full page at the child origin. -/
def ChildFits {m d} {o : Oracle} (s : SlideOracleV2.Interface o)
    (a : Input) (fp p : ℕ) (B : Mat m d) : Prop :=
  (s.area p B).hi ≤ fp+page a.n a.S ∧ Top.RelativeBudget a fp (s.budget p B)

theorem childFits_of_size {m d} {o : Oracle} {s : SlideOracleV2.Interface o}
    {a : Input} {fp p cells words : ℕ} {B : Mat m d}
    (area : (s.area p B).hi ≤ p+cells) (top : (s.budget p B).top ≤ p+cells)
    (wide : (s.budget p B).width ≤ words+addressBits (p+cells)+2)
    (room : p+cells ≤ fp+page a.n a.S) (word : words ≤ stdWidth a) :
    ChildFits s a fp p B :=
  ⟨area.trans room,nestedFits top wide room word⟩

/-- The same return also bounds the whole borrowed coefficient vector,
including the null-pointer case, by the original page endpoint. -/
theorem provider_borrow {m d} {o : Oracle} (s : SlideOracleV2.Interface o)
    {a : Input} {fp p : ℕ} (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (high : 257 < p) (fits : ChildFits s a fp p B) (w : Window)
    (fit : (Placements.pageBudget a fp 0).fits w) (u : Memory)
    (hu : Represents (facts (MV.Rank.seed p B)) u) :
    ∃ v k, Steps w s.code u v k ∧
      k ≤ (query o B).work+SlideOracleV2.extra B ∧
      (v SlideOracle.answerPtr=0 ∨ ∃ sp : ℕ,
        v SlideOracle.answerPtr=(sp : ℤ) ∧ p+2*m*d ≤ sp ∧ sp+d ≤ fp+page a.n a.S) := by
  obtain ⟨v,k,run,_,paid,_,borrow,_⟩ := s.returns p B ad high w
    ⟨fits.2.1.trans fit.1,fits.2.2.trans fit.2⟩ u hu
  refine ⟨v,k,run,paid,?_⟩
  rcases borrow with zero | ⟨sp,ptr,_,low,top⟩
  · exact Or.inl zero
  · exact Or.inr ⟨sp,ptr,(s.heap B high).trans low,top.trans fits.1⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
