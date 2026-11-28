import LinftySVP.Layered.Impl.ReduceBasis.TopKernels

/-! Round-level contracts for the C5 row: `SmallQueries`, `LargeSelects` and
`InstallRules`. The numeric transactions (project, embed, apply and every suffix
core) are the public rules of `TopKernels`. Every round is settled against its
own model work: the select and install children may use their model works
plus `extra M` each (the v2 form), the select wrapper of the direct query is
paid from the install debit as in `small_round_balance`, and all numeric
kernels and glue are paid by the round's second arithmetic charge. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar change)

/-- The projected block of round j of the actual run. -/
abbrev roundBlock {n} (A : RationalBasis n) (j : Fin n) := projectedBlock (rounds A j.val).out j

/-! ### (a) select, owners rb and cslide -/

/-- **(a, d<64)** The query text of the v2 provider in the caller's public
window at the root layout, with the fee of `SlideQueryV2.paid`
(`selected_small`). Its write area stays in the selection area. -/
def SmallQueries (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A → sized w a 2 (wordsB A) →
    ∀ j : Fin a.n, a.n-j.val<64 →
      ∃ (QA : Finset ℕ) (qFee : ℕ),
        QA ⊆ selectArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) (recordBase (frameBase w a.n) a.n)
          (coeffBase (frameBase w a.n) a.n) (a.n-j.val) w.hi ∧ 1∉QA ∧ 257∉QA ∧
        PRule w (SlideQueryV2.code s) QA
          (oracleRegs (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n)
            (workBase (frameBase w a.n) a.n) a.n (a.n-j.val) ++
            [SlideMemory.basis (workBase (frameBase w a.n) a.n) (roundBlock A j)])
          [SlideMemory.coeff (coeffBase (frameBase w a.n) a.n) (selectCoeff (roundBlock A j)).out] qFee ∧
        qFee ≤ (selectCoeff (roundBlock A j)).work+SlideOracleV2.extra (roundBlock A j)+
          SlideQuery.overhead (roundBlock A j) (selectCoeff (roundBlock A j)).out

/-- **(a, d≥64)** The standalone shortVia call frame `shortCall` (history
measure, child layout, child call, readback) in the public window at the root
layout. Its fee is the child's model work plus one `extra M`. -/
def LargeSelects (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A → sized w a 2 (wordsB A) →
    ∀ j : Fin a.n, 64 ≤ a.n-j.val →
      ∃ sFee, PRule w (shortCall (MV.ChildText.short s.code))
          (selectArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) (recordBase (frameBase w a.n) a.n)
            (coeffBase (frameBase w a.n) a.n) (a.n-j.val) w.hi)
          (selectInputs (roundBlock A j) (frameBase w a.n) (workBase (frameBase w a.n) a.n)
            (projectBase (frameBase w a.n)) (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n))
          [reg 3 (frameBase w a.n),
            SlideMemory.coeff (coeffBase (frameBase w a.n) a.n) (selectCoeff (roundBlock A j)).out] sFee ∧
        sFee ≤ (selectCoeff (roundBlock A j)).work+SlideOracleV2.extra (roundBlock A j)

/-! ### (b) install, owner cslide -/

/-- The install allowance: completion and transfer, the width meters, the
child LLL and tidy works, and one `extra M` for the call frame. The rest of
the install debit pays the direct query wrapper (`pooledQueryInstall`). -/
def installAllowance {m d} (M : Mat m d) (z : Coeff d) (cp : ℕ) : ℕ :=
  SlideInstall.denseFee z+SlideInstall.meterFee (installArgs M z) cp+SlideOracleV2.extra M+
    (lll (SlideInstall.tailBasis (installArgs M z))).work+(tidy M (SlideInstall.finalChange (installArgs M z))).work

/-- **(b)** The install transaction (`fullInstall`) in the public window at
the root layout, within the install allowance. -/
def InstallRules : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A → sized w a 2 (wordsB A) →
    ∀ j : Fin a.n,
      ∃ iFee, PRule w installChange (installArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) w.hi)
          (installInputs (roundBlock A j) (selectCoeff (roundBlock A j)).out (frameBase w a.n)
            (workBase (frameBase w a.n) a.n) (projectBase (frameBase w a.n)) (coeffBase (frameBase w a.n) a.n))
          [reg 3 (frameBase w a.n),
            field (frameBase w a.n) 29 (SlidePort.outputBase (workBase (frameBase w a.n) a.n) a.n (a.n-j.val)),
            change (SlidePort.outputBase (workBase (frameBase w a.n) a.n) a.n (a.n-j.val))
              (chosenChange (rounds A j.val).out j)] iFee ∧
        iFee ≤ installAllowance (roundBlock A j) (selectCoeff (roundBlock A j)).out (workBase (frameBase w a.n) a.n)

/-! ### (c) explicit widths, owner cwork -/

/-! ### Settlement -/

theorem copyFee_eq (m d : ℕ) : SlideFrameCopy.copyFee (2*(m*d))=copyCost m d := by
  unfold SlideFrameCopy.copyFee copyCost; ring

/-- The install debit covers completion, meters, the direct wrapper and 151 more. -/
theorem installRoom {m d} (M : Mat m d) (z : Coeff d) (cp : ℕ) :
    SlideInstall.denseFee z+SlideInstall.meterFee (installArgs M z) cp+directExtra M z+151+
      (lll (SlideInstall.tailBasis (installArgs M z))).work+(tidy M (SlideInstall.finalChange (installArgs M z))).work ≤
      (C5.install M z).work := by
  have h1 := pooledQueryInstall (installArgs M z) cp
  have h2 := pooledBalance (installArgs M z) cp
  dsimp only at h2
  have e1 : (installArgs M z).basis=M := rfl
  have e2 : (installArgs M z).coeff=z := rfl
  rw [e1,e2] at h1 h2
  omega

/-- Both selection branches with install stay within the two children's
model works and `2·extra M`. -/
theorem child_small {m d} (M : Mat m d) (z : Coeff d) (cp qFee iFee : ℕ)
    (q : qFee ≤ (selectCoeff M).work+SlideOracleV2.extra M+SlideQuery.overhead M z)
    (i : iFee ≤ installAllowance M z cp) :
    copyCost m d+((3+(3+(3+(3+(3+(11+0))))))+(qFee+(1+0)))+iFee ≤
      (selectCoeff M).work+(C5.install M z).work+2*SlideOracleV2.extra M := by
  have r := installRoom M z cp
  have c := copyFee_eq m d
  unfold installAllowance at i
  unfold directExtra at r
  omega

theorem child_large {m d} (M : Mat m d) (z : Coeff d) (cp sFee iFee : ℕ)
    (q : sFee ≤ (selectCoeff M).work+SlideOracleV2.extra M) (i : iFee ≤ installAllowance M z cp) :
    sFee+iFee ≤ (selectCoeff M).work+(C5.install M z).work+2*SlideOracleV2.extra M := by
  have r := installRoom M z cp
  unfold installAllowance at i
  omega

/-! ### The row -/

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
