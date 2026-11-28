import LinftySVP.Layered.Impl.Terminal.FirstPass
import LinftySVP.Layered.Impl.Terminal.CoordinateMask
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit
open private Termination.flatDet Termination.flat_run from LinftySVP.Layered.Impl.Terminal.FirstPass

def staticWrites (D : Finset ℕ) : Text → Prop
  | .skip => True
  | .atom op => ∀ m, (op.lower bank 0).writeAddress m ∈ D
  | .seq a b | .ifPos _ a b => staticWrites D a ∧ staticWrites D b
  | .whilePos _ b => staticWrites D b

theorem RawPath.static_frame {t m u k} (h : RawPath t m u k) (D : Finset ℕ) (ctrl : ctl ∈ D)
    (all : staticWrites D t) : SameOutside D m u := by
  induction h with
  | skip => exact SameOutside.refl _ _
  | @atom m op det => exact evalBlock_frame (show writesIn D [op] m from ⟨all m,trivial⟩)
  | seq _ _ ha hb => exact (ha all.1).trans (hb all.2)
  | yes _ _ ih => exact ih all.1
  | no _ _ ih => exact (ih all.2).update ctrl 1
  | done => exact (SameOutside.refl _ _).update ctrl 1
  | more _ _ _ a b => exact ((a all).update ctrl 1).trans (b all)

theorem fixed_frame {w t m u k} (p : Steps w t m u k) (D : Finset ℕ) (ctrl : ctl ∈ D)
    (flat : Termination.flatDet t=true) (out : staticWrites D t) : SameOutside D m u := by
  obtain ⟨v,k,h,_⟩ := Termination.flat_run t flat m
  obtain ⟨_,physical⟩ := h.realize
  rw [ReduceBasis.ArrayKernel.uniqueMemory p physical]
  exact h.static_frame D ctrl out

theorem compare_frame {w : Window} {m u : Memory} {k : ℕ} (p : Steps w maskTest m u k) :
    SameOutside ({124,127,ctl}:Finset ℕ) m u :=
  fixed_frame p _ (by simp) (by decide) (by simp [maskTest,staticWrites,Named.Op.lower,bank,Op.writeAddress])

end LinftySVP.Layered.Main.Impl.Terminal.Termination
