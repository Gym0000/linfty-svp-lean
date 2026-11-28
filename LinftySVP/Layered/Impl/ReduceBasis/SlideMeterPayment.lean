import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameMeters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

abbrev PaidRule (t : Text) (D : Finset ℕ) (xs ys : List Slice) (fee : ℕ) := Paid t D (Known xs) (Known ys) fee

theorem startPaid {t D xs ys n} (f : Paid t D (Journal.At (.entry xs)) (Known ys) n) :
    PaidRule t D xs ys n := f.widen (fun _ h _ hx => known_of_mem h hx) (fun _ => id) le_rfl

theorem advancePaid {t rest D E xs ys j Q n k} (f : PaidRule t D xs ys n) (read : Journal.Reads j xs) (inc : D⊆E)
    (tail : Paid rest E (Journal.At (j.write D ys)) Q k) : Paid (.seq t rest) E j.At Q (n+k) :=
  (SlideInstall.keepPaid f inc (fun _ h => Journal.read h read) (fun _ _ h fr out => Journal.record h fr out)).seq tail

theorem finishPaid {j E xs} (read : Journal.Reads j xs) : Paid .skip E j.At (Known xs) 0 :=
  SlideStraightCost.paid (finishRule read) rfl

theorem paidBits (src dst : R) (x : ℤ) :
    PaidRule (MV.bitLength src dst) (SlideMeasure.bitsWrites dst) (scalar src.val x::literals)
      [reg dst.val x.natAbs.size] (9+5*x.natAbs.size) := by
  apply (SlideMeasure.bitMeter src dst x).widen _ _ le_rfl
  · intro u h; simp only [literals,known_cons,known_nil,and_true,reg,scalar_holds] at h; exact ⟨h.2,h.1⟩
  · intro u h; exact ⟨(scalar_holds ..).mpr h,trivial⟩

theorem paidAccum (i k len acc : R) (t : Text) (n fee : ℕ) (val : ℕ → ℤ) (common : List Slice) (W : Finset ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W) (fresh : acc.val∉cursors i k)
    (size : reg len.val n∈common) (zero : reg 44 0∈common) (one : reg 45 1∈common)
    (parkC : Safe (cursors i k) common) (parkW : Safe W common)
    (each : ∀ j : Fin n, PaidRule t W (scalar acc.val (val j.val)::reg i.val j.val::common) [scalar acc.val (val (j.val+1))] fee) :
    PaidRule (MV.times i k len t) (cursors i k ∪ W) (scalar acc.val (val 0)::common) [scalar acc.val (val n)] (SlideMeasure.cost n fee) := by
  let I j (u : Memory) := Known common u ∧ u acc.val=val j
  have loop := SlideMeasure.timesPaid i k len t n fee I W ik il hi hk fi fk fo (by
    intro j a b fr h; exact ⟨transport parkC fr h.1,(fr acc.val fresh).trans h.2⟩) (by
    intro j
    apply SlideInstall.keepPaid (each j) (fun _ h => h)
    · intro u pre; exact ⟨(scalar_holds ..).mpr pre.1.2,(scalar_holds ..).mpr pre.2.1,pre.1.1⟩
    · intro u v pre fr out; exact ⟨transport parkW fr pre.1.1,(scalar_holds ..).mp out.1⟩)
  apply loop.widen _ _ le_rfl
  · intro u pre
    exact ⟨⟨pre.2,(scalar_holds ..).mp pre.1⟩,(scalar_holds ..).mp (known_of_mem pre.2 size),
      (scalar_holds ..).mp (known_of_mem pre.2 zero),(scalar_holds ..).mp (known_of_mem pre.2 one)⟩
  · intro u h; exact ⟨(scalar_holds ..).mpr h.2,trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
