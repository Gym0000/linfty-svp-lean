import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeter
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLayout
import LinftySVP.Layered.Impl.ReduceBasis.TopFillPeak
import LinftySVP.Layered.Proofs.C5.WorkBits

/-! Exact LLL call boundary and ledger widths of the selected install. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (reg basis change)
open SlideInstall

abbrev roundArgs {n} (A : RationalBasis n) (j : Fin n) :=
  Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out

def finishBase {m d} (args : SlidePort.Args m d) (fp : ℕ) :=
  bufferStart (SlidePort.scratchBase fp args .install) m d

abbrev TailRegs (w : Window) {m d} (p : ℕ) (B : Mat m d) :=
  Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
    [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
      change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work

/-- Only the original array kernel, including the zero-column final round. -/
def InstallLLL : Prop :=
  ∀ (a : Main.Input) (A : RationalBasis a.n), Top.ReachableRequest a A → ∀ (j : Fin a.n)
    (fp : ℕ), 257 < fp → ∀ w,
    (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w →
    TailRegs w (finishBase (roundArgs A j) fp) (tailBasis (roundArgs A j))

theorem tail_fuel_in_page {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) : LLL.initialFuel (tailBasis (roundArgs A j)) ≤ page a.n a.S := by
  let B := Widths.installTail (Top.roundBlock A j)
  let d := (a.n-j.val)-1
  have hx := Widths.two a
  have bw : width B ≤ (Widths.scale a)^590 := (Widths.install_matrices reach j).tail
  have full : FullColRank B := Widths.tail_rank _ (Widths.projected_rank reach j) (by omega)
  have poly (x t s : ℕ) (hx : 2 ≤ x) (ht : t ≤ x^590) (hs : s ≤ x) :
      4*(6*t*s*s+2) ≤ x^602 := by c5_matrix_bound hx
  have bound := (Widths.fuel_explicit B full).trans (poly _ _ d hx bw (((Nat.sub_le ..).trans (Nat.sub_le ..)).trans (Widths.dimension a)))
  let y := a.n+a.S+2
  have pow : (Widths.scale a)^602 ≤ y^1204 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left (ShortPage.scale_upper a) 602
  have inPage : y^2048 ≤ page a.n a.S :=
    (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a.n))
  exact bound.trans (pow.trans ((Nat.pow_le_pow_right (by (dsimp [y]; omega)) (by decide)).trans inPage))

private theorem rounds_work_le {n} (A : RationalBasis n) {i k : ℕ} (ik : i ≤ k) :
    (rounds A i).work ≤ (rounds A k).work := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ k ih =>
    by_cases le : i ≤ k
    · rw [rounds,C5.Run.work_bind]
      exact (ih le).trans (Nat.le_add_right ..)
    · obtain rfl : i=k+1 := by omega
      exact le_rfl

theorem finish_ledger {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) :
    let args := roundArgs A j
    let T := C5.lll (tailBasis args)
    let R := C5.tidy args.basis (finalChange args)
    (arithmeticFee (measureArg args)+T.localOps+R.localOps).size ≤ stdWidth a ∧
      (max (max (measureArg args) T.peak) R.peak).size ≤ stdWidth a := by
  intro args T R
  let I := C5.install args.basis args.coeff
  have localOps : I.localOps ≤ I.work := Nat.le_add_right ..
  have peak : I.peak ≤ I.work := Top.FillPeak.installGood _ _
  have next := (Top.rounds_next A j).2
  have later := rounds_work_le A (show j.val+1 ≤ a.n by omega)
  have last := Top.final_work A
  have ir : I.work ≤ (oneRound (rounds A j.val).out j).work := by
    rw [(Top.round_work (rounds A j.val).out j)]
    exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have model := install_model args
  have opEq : I.localOps=arithmeticFee (measureArg args)+T.localOps+R.localOps := congrArg Run.localOps model
  have pkEq : I.peak=max (max (measureArg args) T.peak) R.peak := congrArg Run.peak model
  rw [←opEq,←pkEq]
  exact ⟨(Nat.size_le_size (localOps.trans (by omega))).trans (reachable_work_bits reach),
    (Nat.size_le_size (peak.trans (by omega))).trans (reachable_work_bits reach)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
