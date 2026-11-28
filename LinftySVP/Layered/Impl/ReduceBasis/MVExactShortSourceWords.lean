import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourcePreparedWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideShort
open OperandReplay

private abbrev tight {m d} (child : ℕ) (D : Mat m d) : Window :=
  ⟨258,(shortBudget₂ child D).top,shortWords m d (width D),by decide⟩

private theorem tightFits {m d} (child : ℕ) (D : Mat m d) : (shortBudget₂ child D).fits (tight child D) :=
  ⟨le_rfl,by simp [Window.env,shortBudget₂]⟩

private theorem tightWidth {m d} (child : ℕ) (D : Mat m d) :
    ((tight child D).env 0).width=(shortBudget₂ child D).width := by
  simp [Window.env,shortBudget₂]

def sourceWords (X : ℕ) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u, P u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State)
    (fun v i => ∀ z∈operands v i, bits z≤X)

local notation "Checked" => OperandProofs.LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.preparedEndpoint₂

theorem calledWords (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    sourceWords (shortBudget₂ child D).width (SlideSelectedV2.called (SlideOracleV2.basicProvider basic))
      (Known (openingOut l D)) := by
  intro l u hu
  obtain ⟨_,_,path⟩ := OperandProofs.LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.shortCalledIn Checked
    (fun B h => UniformPrepared.preparedWords₂_le B h) D large ad child high (tight child D) (tightFits child D) u hu
  rw [←tightWidth]
  exact OperandSteps.atSource path

theorem suffixWords {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    sourceWords (shortBudget₂ child D).width (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls) := by
  intro l r u hu
  obtain ⟨_,_,path⟩ := OperandProofs.LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.shortSuffixIn Checked
    (fun B h => UniformPrepared.preparedWords₂_le B h) D large ad child high (tight child D) (tightFits child D) u hu
  rw [←tightWidth]
  exact OperandSteps.atSource path

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
