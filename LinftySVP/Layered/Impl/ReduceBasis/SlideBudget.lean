import LinftySVP.Layered.Impl.ReduceBasis.SlidePaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidy
import LinftySVP.Layered.Impl.ReduceBasis.LLLEntry
import LinftySVP.Layered.Impl.ReduceBasis.ArrayAudit
import LinftySVP.Layered.Impl.ReduceBasis.ArrayReturn

/-! A semantic path's chosen step ceiling can be padded arbitrarily. The
least uniform ceiling of actual returns is independent of a chosen proof
and gives the exact remaining predicate for pooled model-unit funding. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBudget
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def CoversSteps (t : Text) (P : Memory → Prop) (fee : ℕ) : Prop :=
  ∀ m, P m → ∀ w v n, Steps w t m v n → n≤fee

theorem bounded {t D P Q} (f : SlideSteps.Fragment t D P Q) : ∃ k, CoversSteps t P k := by
  obtain ⟨b,run⟩ := f
  refine ⟨b.steps,?_⟩
  intro m hm w v n path
  obtain ⟨_,j,st,bd,_,_⟩ := run b.window b.fits_window m hm
  exact (SlideFuel.count_unique path st).le.trans bd

noncomputable def actual {t D P Q} (f : SlideSteps.Fragment t D P Q) : ℕ := by
  classical
  exact Nat.find (bounded f)

theorem actual_covers {t D P Q} (f : SlideSteps.Fragment t D P Q) : CoversSteps t P (actual f) := by
  classical
  exact Nat.find_spec (bounded f)

theorem actual_le_iff {t D P Q} (f : SlideSteps.Fragment t D P Q) (fee : ℕ) :
    actual f ≤ fee ↔ CoversSteps t P fee := by
  classical
  exact ⟨fun h m hm w v n st => (actual_covers f m hm w v n st).trans h,fun h => Nat.find_min' (bounded f) h⟩

theorem paid_iff {t D P Q} (f : SlideSteps.Fragment t D P Q) (fee : ℕ) :
    Paid t D P Q fee ↔ actual f ≤ fee := by
  rw [actual_le_iff]
  constructor
  · rintro ⟨b,run⟩ m hm w v n path
    obtain ⟨_,_,st,bd,_,_⟩ := run b.window b.fits_window m hm
    exact (SlideFuel.count_unique path st).le.trans bd
  · intro paid
    obtain ⟨b,run⟩ := f
    refine ⟨b,fun w fit m hm => ?_⟩
    obtain ⟨v,n,st,_,fr,hq⟩ := run w fit m hm
    exact ⟨v,n,st,paid m hm w v n st,fr,hq⟩

theorem tidyFragment {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :
    let l := LLL.layout p m d hp (fun _ => none)
    SlideSteps.Fragment SlideTidy.code (LLL.owned p m d)
      (Represents (l.store (LLL.basicHeaders p m d) (LLL.initialData B U).grid))
      (fun v => LLL.decode p m d v=C5.tidy B U) :=
  ⟨SlideTidy.budget hp B U,fun w fit u hu => SlideTidy.run hp B U w fit u hu⟩

theorem lllFragment {p m d} (hp : 257<p) (B : Mat m d) :
    let l := LLL.layout p m d hp (fun _ => none)
    SlideSteps.Fragment LLL.arrayCode (LLL.owned p m d) (Represents (l.store (LLL.basicHeaders p m d) (LLL.bare B).grid))
      (fun v => LLL.decode p m d v=C5.lll B) := by
  intro l
  let f := LLL.arrayPath hp B
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bd,fr,post⟩ := returnFrame l (LLL.cover hp _) f w u fit h
  exact ⟨v,k,st,bd,fr,LLL.readback hp B v post⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBudget
