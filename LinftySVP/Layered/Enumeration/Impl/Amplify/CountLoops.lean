import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle
import LinftySVP.Layered.Impl.Amplify.Layout

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

set_option linter.unusedSimpArgs false

def counterWrites : Finset ℕ := Finset.Ico 4 13 ∪ {ctl}

theorem bankFits {p : Prices} {a : Input} : 256 < (p.window a).hi := by
  have h := (Image.windowBounds p a).1
  change cap a.n a.S ≤ _ at h
  have top : 258 ≤ cap a.n a.S := by unfold cap; omega
  omega

theorem counter_width {p : Prices} {a : Input} {k : ℕ}
    (hk : k ≤ a.n + 1) : bits (k : ℤ) ≤ ((p.window a).env 0).width := by
  apply value_word
  apply le_trans _ (Main.Impl.Amplify.small_width a (Image.windowBounds p a).2)
  exact hk.trans (by nlinarith)

end LinftySVP.Layered.Enumeration.Impl.Amplify
