import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support
import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayCost

/-! `SlideTidy.code` (Gram, size reduction, matrix compose and the four
width meters) in the caller's public window with an explicit count taken from any
`Within` ceiling (cslide's `SlideTidy.arrayPaid hp B U full unit bg` gives
`SlideTidy.tidyFee B U`), the canonical frame `LLL.owned` and the canonical
readback `LLL.decode = C5.tidy B U`. The remaining premise is window safety
`TidySafe`, stated on the canonical seed. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

/-- A `Within` step ceiling of one path bounds every run from its store. -/
theorem withinCount {t : Text} {s u : Store} {n : ℕ} (f : SlideArrayCost.Within t s u n) :
    ∀ m, Represents s m → ∀ (w : Window) v k, Steps w t m v k → k ≤ n := by
  obtain ⟨P,bd⟩ := f
  intro m hm w v k st
  obtain ⟨v',k',st',bk,-,-⟩ := P.run P.budget.window m P.budget.fits_window hm
  exact (SlideFuel.count_unique st st').le.trans (bk.trans bd)

/-- Window safety of tidy from its canonical seed. -/
def TidySafe (w : Window) {m d : ℕ} (p : ℕ) (hp : 257<p) (B : Mat m d) (U : Change d) : Prop :=
  ∀ u, Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid) u →
    ∃ v k, Steps w SlideTidy.code u v k

theorem tidySafe_of_T (w : Window) {m d : ℕ} (p : ℕ) (hp : 257<p) (B : Mat m d) (U : Change d) {out : Store}
    (f : TPath w.hi (w.env 0).width SlideTidy.code
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid) out) :
    TidySafe w p hp B U :=
  f.safe w le_rfl le_rfl

/-- tidy in the public window; the count is any `Within` ceiling of the
canonical run (e.g. `SlideTidy.arrayPaid hp B U full unit (fun _ => none)`,
count `SlideTidy.tidyFee B U`). -/
theorem tidyP (w : Window) {m d : ℕ} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257<p) {out : Store} {fee : ℕ}
    (count : SlideArrayCost.Within SlideTidy.code
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid) out fee)
    (safe : TidySafe w p hp B U) :
    Top.PFrag w SlideTidy.code (LLL.owned p m d)
      (Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid))
      (fun v => LLL.decode p m d v=C5.tidy B U) fee :=
  fragP (SlideBudget.tidyFragment hp B U) (withinCount count) safe

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
