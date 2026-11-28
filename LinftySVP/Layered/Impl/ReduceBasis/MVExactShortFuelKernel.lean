import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelShell
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRequiredTops
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Window

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage FasterSVP.GDD26
open private extraTwo from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSites

theorem shortKernelWordsAt {m d i j s e k child} {w : Window} (D : Mat m d)
    (fit : (shortBudget₂ child D).fits w) (dim : i+j+2 ≤ m+d+2) (bd : s+2 ≤ (m+d+2)^e*(width D+2))
    (factor : 8388608 ≤ (m+d+2)^k) (degree : k+8+e ≤ 256) : Kern4.kernelWords i j s ≤ (w.env 0).width := by
  let x := m+d+2
  have word : x^256*(width D+2)+_+2 ≤ _ := fit.2
  calc
    _ ≤ x^k*x^8*(x^e*(width D+2)) := Nat.mul_le_mul (Nat.mul_le_mul factor (Nat.pow_le_pow_left dim 8)) bd
    _ = x^(k+8+e)*(width D+2) := by simp only [pow_add,Nat.mul_assoc]
    _ ≤ x^256*(width D+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [x]; omega) degree)
    _ ≤ _ := by omega

/-- A single linear word allowance serves all LLL visits of one copied matrix.
The address bound is the one at its actual placement. -/
theorem shortLLLAt {m d i j e} (D : Mat m d) (H : Mat i j) (rank : FullColRank H)
    (p : ℕ) (hp : 257<p) (child : ℕ) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (dim : i+j+2 ≤ m+d+2) (bd : width H+2 ≤ (m+d+2)^e*(width D+2)) (degree : e+31 ≤ 256)
    (room : Kern3.requiredTop p H ≤ (shortBudget₂ child D).top) :
    Top.PRule w LLL.arrayCode (LLL.owned p i j) [reg 160 i,reg 161 j,reg 164 p,SlideMemory.basis p H]
      [reg 194 (LLL.uBase p i j),reg 216 (lll H).localOps,reg 217 (lll H).peak,
        change (LLL.uBase p i j) (lll H).out] (lll H).work := by
  apply Kern4.lllRegsP_linear w H p hp rank ((le_max_left ..).trans (room.trans fit.1))
  exact shortKernelWordsAt (k := 23) D fit dim bd (Nat.pow_le_pow_left (by omega : 2 ≤ m+d+2) 23) (by omega)

/-- Both sides of the prepared call and the prepared call itself for every
actual basic request, at any position with its dense arena and kernel top. -/
theorem shortVisitedBasicIn {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d i j} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (H : Mat i j)
    (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls)
    (p child : ℕ) (high : 257<p) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (space : p+64*2^j*(i+j+2)^2 ≤ (shortBudget child D).top)
    (top : Kern3.requiredTop (BasicPreparation.scratch p i j) H ≤ (shortBudget₂ child D).top) :
    BasicShell w p H ∧ BasicIn w p H := by
  let q := SlideHistory.record (@basicMV) H
  let x := m+d+2
  have hx : 8 ≤ x := (shortScaleBounds D large ad).1
  obtain ⟨_,_,_,dim,domain⟩ := shortQueryDimensions D large ad q hit
  have wh := extraTwo hx (show 0<width D+2 by omega) (short_visited_width D large ad q hit)
  have core := shortLLLAt D H domain.independent (BasicPreparation.scratch p i j)
    (by dsimp [BasicPreparation.scratch]; omega) child w fit dim wh (by decide) top
  have old := (shortBudget₂_covers child D).fits fit
  have shell := (shortBasicShellAt D large ad H hit child p high w fit (space.trans old.1)).2
    (InstallWindow.ofPFrag core).safety
  exact ⟨shell,basicIn_of_endpoint rb D H child p high w old space (short_prepared_words law D large ad q hit) shell⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
