import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInPop
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelax

/-! Explicit-window (`FragW`) execution of `Relax.body` (`trial`, `decision`,
`bill`, `commit`) using `scoreFlexW` and `addZW` with the sharpest stride bound. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option linter.unusedSimpArgs false

/-! ### Polynomial width bound for `originWords` up to `2 * E` -/

/-! ### `Relax.trialParts` -/

/-! ### `Relax.occupiedParts`, `Relax.inspect`, and `Relax.decisionParts` -/

/-! ### `Relax.billParts`, `tagCopy`, `Relax.commitCode`, and `Relax.body` -/

theorem tagCopyW {d} (src : R) (sh : 120 ≤ src.val) (ne : src.val ≠ Relax.old.val)
    (z : Coeff d) (dp k T X : ℕ) (high : 257 < dp) (sep : dp + d ≤ k)
    (cap : 257 ≤ T) (kT : k + 1 + d ≤ T) (addrW : T.size ≤ X) (vals : ∀ i, bits (z i) ≤ X) :
    FragW (UniformVEnum.tagCopy src) (Relax.storeWrites k d)
      (fun a => a Relax.slot.val = (k : ℤ) ∧ a src.val = (dp : ℤ) ∧ a rank.val = (d : ℤ) ∧
        Literals a ∧ CoeffAt a dp z) (fun _ => True) T X :=
  installSlotW src sh ne z dp k T X high sep cap kT addrW vals

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
