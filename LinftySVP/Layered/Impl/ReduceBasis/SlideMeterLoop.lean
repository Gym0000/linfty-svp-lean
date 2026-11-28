import LinftySVP.Layered.Impl.ReduceBasis.SlideMeasuredBits
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem uniformPaid {t D P Q fee} (f : Paid t D P Q fee) : SlideSteps.Fragment t D P Q := by
  obtain ⟨b,go⟩ := f
  exact ⟨{b with steps := fee},go⟩

theorem bitsRegs (src dst : R) (x : ℤ) :
    Rule (MV.bitLength src dst) (SlideMeasure.bitsWrites dst)
      (scalar src.val x :: literals) [reg dst.val x.natAbs.size] := by
  apply Fragment.weaken (uniformPaid (SlideMeasure.bitMeter src dst x))
  · intro u h
    simp only [literals,known_cons,known_nil,and_true,reg,scalar_holds] at h
    exact ⟨h.2,h.1⟩
  · intro u h; exact ⟨(scalar_holds ..).mpr h,trivial⟩

theorem bitsNat (src dst : R) (x : ℕ) :
    Rule (MV.bitLength src dst) (SlideMeasure.bitsWrites dst) (reg src.val x::literals) [reg dst.val x.size] :=
  bitsRegs src dst (x : ℤ)

/-- Fixed inputs and a scalar accumulator across the actual MV.times loop.
Only the finitely many iterations of the selected dimensions contribute to the budget. -/
theorem timesAccum (i k len acc : R) (t : Text) (n : ℕ) (val : ℕ → ℤ) (common : List Slice) (W : Finset ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W) (fresh : acc.val∉cursors i k)
    (size : reg len.val n∈common) (zero : reg 44 0∈common) (one : reg 45 1∈common)
    (parkC : Safe (cursors i k) common) (parkW : Safe W common)
    (each : ∀ j : Fin n, Rule t W (scalar acc.val (val j.val)::reg i.val j.val::common) [scalar acc.val (val (j.val+1))]) :
    Rule (MV.times i k len t) (cursors i k ∪ W) (scalar acc.val (val 0)::common) [scalar acc.val (val n)] := by
  classical
  let I j (u : Memory) := Known common u ∧ u acc.val=val j
  let b (j : Fin n) := Classical.choose (each j)
  let fee := Finset.univ.sup fun j => (b j).steps
  have loop := SlideMeasure.timesPaid i k len t n fee I W ik il hi hk fi fk fo (by
    intro j a b fr h
    exact ⟨transport parkC fr h.1,(fr acc.val fresh).trans h.2⟩) (by
    intro j
    have run := Classical.choose_spec (each j)
    refine ⟨b j,fun w fit u pre => ?_⟩
    obtain ⟨v,k,st,bd,fr,out⟩ := run w fit u ⟨(scalar_holds ..).mpr pre.1.2,(scalar_holds ..).mpr pre.2.1,pre.1.1⟩
    exact ⟨v,k,st,bd.trans (Finset.le_sup (s := Finset.univ) (f := fun t => (b t).steps) (Finset.mem_univ j)),
      fr,transport parkW fr pre.1.1,(scalar_holds ..).mp out.1⟩)
  apply Fragment.weaken (uniformPaid loop)
  · intro u pre
    exact ⟨⟨pre.2,(scalar_holds ..).mp pre.1⟩,(scalar_holds ..).mp (known_of_mem pre.2 size),
      (scalar_holds ..).mp (known_of_mem pre.2 zero),(scalar_holds ..).mp (known_of_mem pre.2 one)⟩
  · intro u h; exact ⟨(scalar_holds ..).mpr h.2,trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
