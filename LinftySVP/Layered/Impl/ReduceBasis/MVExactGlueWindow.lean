import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren
import LinftySVP.Layered.Impl.ReduceBasis.MVExactWindowStagesV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

/-- Keep the postcondition of the deterministic fragment on the actual caller-window path. -/
theorem gluePost {w t E P Q} (semantic : Fragment t E P Q)
    (path : ∀ u, P u → ∃ v k, Steps w t u v k) : WindowRun w t P Q :=
  InstallWindow.recover semantic path

theorem glueRegistersGuard {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {w : Window} (fit : (reserveStar.budget p B).fits w) :
    ctl<w.hi ∧ d.size ≤ (w.env 0).width := by
  have room := (reserve_visit_placement p B ad hp).flatRoom.trans fit.1
  have sep := visit_separation p B (reserveTop p B)
  change (visitExit p B d (reserveTop p B)).cursor ≤ w.hi at room
  have sq := Nat.le_mul_self d
  exact ⟨by change 256<w.hi; omega,Top.abBelow (by omega)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
