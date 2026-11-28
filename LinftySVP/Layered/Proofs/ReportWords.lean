import LinftySVP.Layered.Proofs.ListWordsBound

/-! Word bounds for differences of occurrence pairs returned at a common root. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Model

open private magExp from LinftySVP.Layered.Proofs.ListWords
open private listDen listDen_pos list_context build_entries entry_words
  from LinftySVP.Layered.Proofs.ListWordsBound

theorem reportWordsBound_holds : ForReductions fun r => ListWordsBound r → ReportWordsBound r := by
  intro r spec _ a d z hn xs ys hxs hys x hx y hy
  obtain ⟨widths, hbudget⟩ := list_context spec hn
  have hxEntry := (build_entries widths hn xs hxs).2 x hx
  have hyEntry := (build_entries widths hn ys hys).2 y hy
  apply entry_words a (listDen_pos d) hbudget
  constructor
  · intro i
    exact (Rat.sub_den_dvd_lcm (x i) (y i)).trans (Nat.lcm_dvd (hxEntry.1 i) (hyEntry.1 i))
  · intro i
    change |((x i - y i : ℚ) : ℝ)| ≤ (2 : ℝ) ^ magExp a
    rw [Rat.cast_sub]
    calc
      |(x i : ℝ) - (y i : ℝ)| ≤ |(x i : ℝ)| + |(y i : ℝ)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (x i : ℝ) 0 (y i : ℝ)
      _ ≤ (2 : ℝ) ^ magExp a := by linarith only [hxEntry.2 i, hyEntry.2 i]

end LinftySVP.Layered.Main
