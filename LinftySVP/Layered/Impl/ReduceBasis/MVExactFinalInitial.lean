import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlue
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Window

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideMemory

/-- Register rule supplied by `Kern4.lllRegsP_any₂`, with caller-chosen Gram width. -/
abbrev Kern4Rule : Prop :=
  ∀ (w : Window) {m d W : ℕ} (B : Mat m d) (q : ℕ) (hq : 257 < q),
    SlideLLL.Numerical hq B → Kern4.StartWidths₂ w.hi (w.env 0).width q m d W B →
    Kern4.VisitBounds₂ (w.env 0).width B → Kern3.ArrayRule w q B

/-- The first LLL runs in every window fitting the parent reservation. -/
theorem reserveInitialLLL_of_kern4 (kernel : Kern4Rule) : ReserveInitialLLL := by
  intro m d p B hp ad w fit
  let q := firstScratch (p+2*m*d) d
  have hq : 257 < q := by dsimp [q, firstScratch]; omega
  rw [reserve_budget] at fit
  obtain ⟨top, word⟩ := fit
  obtain ⟨arena, fuel⟩ := max_le_iff.mp ((reserve_start_required p B ad hp).trans top)
  have wide : Kern4.kernelWords m d (width B) ≤ (w.env 0).width :=
    (Kern4.kernelWords_le_reserveWords m d _).trans
      ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans word))
  have start := Kern4.startWidths₃_linear B ad.independent arena (Kern.window_bits w)
    (le_trans (by unfold Kern4.kernelWords; ring_nf; omega) wide)
  have entry : Kern4.StartWidths₂ w.hi (w.env 0).width q m d (ShortPage.gramData B) B :=
    ⟨start.toStartOperands, fuel⟩
  have run := kernel w B q hq (SlideLLL.numerical hq B ad.independent) entry
    (Kern4.visitBounds₂_linear B ad.independent wide)
  exact (InstallWindow.ofPFrag (run)).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
