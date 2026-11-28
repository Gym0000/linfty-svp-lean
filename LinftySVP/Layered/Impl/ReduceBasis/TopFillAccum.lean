import LinftySVP.Layered.Impl.ReduceBasis.TopFillBits

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory

theorem fillAccumP (w : Window) (i k len acc : R) (t : Text) (n fee : ℕ) (val : ℕ → ℤ)
    (common : List Slice) (W : Finset ℕ) (high : 256<w.hi) (nb : n<w.hi)
    (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W) (fresh : acc.val∉cursors i k)
    (size : reg len.val n∈common) (zero : reg 44 0∈common) (one : reg 45 1∈common)
    (parkC : Safe (cursors i k) common) (parkW : Safe W common)
    (each : ∀ j : Fin n, PRule w t W (scalar acc.val (val j.val)::reg i.val j.val::common)
      [scalar acc.val (val (j.val+1))] fee) :
    PRule w (MV.times i k len t) (cursors i k ∪ W) (scalar acc.val (val 0)::common)
      [scalar acc.val (val n)] (SlideMeasure.cost n fee) := by
  let I j (u : Memory) := Known common u ∧ u acc.val=val j
  have loop := fillTimesP w i k len t n fee I W high nb ik il hi hk fi fk fo (by
    intro j a b fr h; exact ⟨transport parkC fr h.1,(fr acc.val fresh).trans h.2⟩) (by
    intro j
    apply (each j).weaken
    · intro u pre; exact ⟨(scalar_holds ..).mpr pre.1.2,(scalar_holds ..).mpr pre.2.1,pre.1.1⟩
    · intro u v pre fr out; exact ⟨transport parkW fr pre.1.1,(scalar_holds ..).mp out.1⟩
    · exact fun _ h => h
    · exact le_rfl)
  apply loop.weaken
  · intro u pre
    exact ⟨⟨pre.2,(scalar_holds ..).mp pre.1⟩,(scalar_holds ..).mp (known_of_mem pre.2 size),
      (scalar_holds ..).mp (known_of_mem pre.2 zero),(scalar_holds ..).mp (known_of_mem pre.2 one)⟩
  · intro _ u _ _ h; exact ⟨(scalar_holds ..).mpr h.2,trivial⟩
  · exact fun _ h => h
  · exact le_rfl

theorem fillPrefixNonneg {n} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (k : ℕ) :
    0 ≤ LLL.prefSum f k := Finset.sum_nonneg (fun i _ => h i)

theorem fillPrefixLe {n} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (k : ℕ) :
    LLL.prefSum f k ≤ ∑ i, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
