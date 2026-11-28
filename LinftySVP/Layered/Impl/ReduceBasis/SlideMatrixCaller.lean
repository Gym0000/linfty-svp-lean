import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryChain
import LinftySVP.Layered.Impl.ReduceBasis.SlideApplyRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def params (fp ms ds ps m d p : ℕ) := [reg 3 fp,field fp ms m,field fp ds d,field fp ps p]

theorem params_ok {fp ms ds ps m d p u} :
    Known (params fp ms ds ps m d p) u ↔ SlideDescriptors.Source fp ms ds ps m d p u := by
  simp [params,Known,reg,field,SlideDescriptors.Source]

/-- Save the two descriptor pointers used by the dense multiplication caller. -/
theorem applyLayout (fp ms ds ps m d p : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.layout ms ds ps) Bank (params fp ms ds ps m d p)
      [reg 194 (LLL.uBase p m d),reg 173 (SizePass.baseR p m d)] := by
  apply Fragment.weaken (SlideDescriptors.layout fp ms ds ps m d p hf)
    (fun _ h => params_ok.mp h)
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds]
  exact ⟨h 34 _ rfl,h 13 _ rfl⟩

theorem applyKernel {m d} (B : Mat m d) (U : Change d) (fp ms ds ps p : ℕ)
    (hf : 257<fp) (hp : 257<p) :
    Rule (seqs [SlideWorkspace.layout ms ds ps,SlideApply.code]) (LLL.owned p m d)
      (params fp ms ds ps m d p ++ [basis p B, change (LLL.uBase p m d) U])
      [basis (SizePass.baseR p m d) (applyChange B U)] := by
  let xs := [basis p B,change (LLL.uBase p m d) U]
  have uh : p ≤ LLL.uBase p m d := by
    simp [LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have keep : Safe Bank xs := by
    simp only [xs,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i lo hi <;> simp [SlideDescriptors.bank] <;> omega
  have sub : Bank ⊆ LLL.owned p m d := by intro i hi; simp [SlideDescriptors.bank,LLL.owned] at *; omega
  have f := (SlideDescriptors.layout fp ms ds ps m d p hf).weaken
    (P' := Known (params fp ms ds ps m d p ++ xs))
    (fun u h => params_ok.mp ((known_append _ _ _).mp h).1) (fun _ => id)
  have prep := SlideCount.retain f sub (fun u v pre fr desc =>
    And.intro desc (transport keep fr ((known_append _ _ _).mp pre).2))
  apply Fragment.seq prep
  apply Fragment.seq (g := SlideSwitch.skip _ _)
  apply Fragment.weaken (SlideApply.dense hp B U)
  · intro u h; exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro _ h; exact ⟨h,trivial⟩

/-- The argument and dense buffers lie outside the local frame and below
the temporary numerical arena. Caller output can alias either incoming plane. -/
structure MatrixRoom (m d : ℕ) where
  fp : ℕ
  b : ℕ
  u : ℕ
  out : ℕ
  p : ℕ
  high : 257<fp
  frameEnd : fp+SlideCalls.frameWords ≤ p
  basisFrame : Apart fp b (2*(m*d))
  changeFrame : Apart fp u (2*(d*d))
  outFrame : Apart fp out (2*(m*d))
  basisEnd : b+2*(m*d) ≤ p
  changeEnd : u+2*(d*d) ≤ p
  outEnd : out+2*(m*d) ≤ p

def applyArea {m d} (a : MatrixRoom m d) :=
  Bank ∪ {a.fp+42,a.fp+43,a.fp+48} ∪ Finset.Ico a.p (LLL.limit a.p m d) ∪ Finset.Ico a.out (a.out+2*(m*d))

theorem numericalRoom (p m d : ℕ) :
    p+2*(m*d) ≤ SizePass.baseR p m d ∧
    SizePass.baseR p m d+2*(m*d) = LLL.uBase p m d ∧
    LLL.uBase p m d+2*(d*d) ≤ LLL.limit p m d := by
  refine ⟨?_,rfl,?_⟩
  · dsimp [SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  · dsimp [LLL.limit,LLL.cacheBase,LLL.vBase]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
