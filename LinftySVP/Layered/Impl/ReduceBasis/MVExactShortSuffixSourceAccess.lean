import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixFrontChart
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixBackChart
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTrailingChart
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceAssembly

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideShort PointerChart
open private ShortBank.suffixQuiet from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceFootprint

private theorem backReady : (Suffix.returned (Suffix.frontTable (lowered Suffix.front).size)).supplies
    Suffix.backEntry=true := by decide +kernel

theorem suffixFixed {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    sourceFixed (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls) := by
  intro l r u hu
  let H := projected (@basicMV) D (half d)
  obtain ⟨wa,v,k,head,seed⟩ := Suffix.frontSeed D child high u hu
  obtain ⟨lo,span,_⟩ := SlideOracleV2.half_range large
  have hk : 0 < half d := by omega
  have hm := ad.columns_le_rows
  have input := Suffix.initialHolds l D r (by omega) (by omega) hk hu.1
  obtain ⟨fixed₁,typed⟩ := Suffix.frontChecked high input head
  have pHigh : 257 < l.work := by short_layout l
  have good := SlideOracleV2.short_head_input (@basicMV) D ad (half d) lo span (basic_exact _)
  obtain ⟨b,go⟩ := basic_of_endpoint rb l.work H good pHigh
  obtain ⟨z,j,body,_,_⟩ := go b.window b.fits_window v seed
  have check := basicFixed rb H good l.work pHigh v seed
  rw [Executed.of_steps body] at check
  have out := Suffix.returnedHolds H pHigh l.high (by short_layout l) seed typed body
  have after := row_weaken l.high out backReady
  rw [←Suffix.backStart] at after
  exact atCut (Suffix.regroup Mapped.basicCode) ShortBank.suffixQuiet l.high head fixed₁ body
    (placeFixed body check) Suffix.backChecked after _

theorem suffixAccess {R} (rb : UniformPreparedSpec.Endpoint R) {m d} (D : Mat m d) (large : 4 ≤ d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257 < child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    sourceAccess (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) (shortBudget₂ child D).width
      (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls) :=
  suffixAccess_of_fixed (basic_of_endpoint rb) D large ad child high (suffixFixed rb D large ad child high)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
