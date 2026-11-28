import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceAssembly
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPlacement

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

structure FixedPaid (t : Text) (area : Finset ℕ) (P Q : Memory → Prop) (fee : ℕ) : Prop where
  spec : Paid t area P Q fee
  fixed : sourceFixed t P

theorem FixedPaid.placed {t A P Q fee w u v n} (f : FixedPaid t A P Q fee) (h : P u)
    (run : Steps w t u v n) : PlacedFixed t u n :=
  placeFixed run (Executed.of_steps run ▸ f.fixed u h)

theorem physicalStepsAtCount {t u v} (path : Physical t u v) : ∃ w, Steps w t u v (Executed.count t u) := by
  obtain ⟨b,go⟩ := path
  obtain ⟨k,st,_⟩ := go b.window b.fits_window
  exact ⟨_,Executed.of_steps st ▸ st⟩

theorem FixedPaid.execution {t A P Q fee u} (f : FixedPaid t A P Q fee) (pre : P u) :
    ∃ v w, Physical t u v ∧ Q v ∧ Steps w t u v (Executed.count t u) ∧ PlacedFixed t u (Executed.count t u) := by
  obtain ⟨v,path,_,post⟩ := SlideMemory.PhysicalRule.uniform f.spec.fragment u pre
  obtain ⟨w,st⟩ := physicalStepsAtCount path
  exact ⟨v,w,path,post,st,f.placed pre st⟩

theorem FixedPaid.seq {a b A P Q S fee bill} (f : FixedPaid a A P Q fee) (g : FixedPaid b A Q S bill) :
    FixedPaid (.seq a b) A P S (fee+bill) := by
  refine ⟨f.spec.seq g.spec,fun u hu => ?_⟩
  obtain ⟨v,_,head,mid,st,left⟩ := f.execution hu
  obtain ⟨z,_,tail,_,_,right⟩ := g.execution mid
  rw [Executed.seq head tail]
  exact (left.seq st right) _ rfl rfl _ (At.self _)

theorem FixedPaid.fromPlaced {t A P Q fee} (p : Paid t A P Q fee)
    (fix : ∀ {u v w n}, P u → Steps w t u v n → PlacedFixed t u n) : FixedPaid t A P Q fee := by
  refine ⟨p,fun u pre => ?_⟩
  obtain ⟨v,path,_,_⟩ := SlideMemory.PhysicalRule.uniform p.fragment u pre
  obtain ⟨_,st⟩ := physicalStepsAtCount path
  exact fix pre st _ rfl rfl _ (At.self _)

theorem FixedPaid.changePre {s t A B P Q P' Q' fee bill} (eq : Grid.Link.Equiv s t)
    (f : FixedPaid s A P Q fee) (spec : Paid t B P' Q' bill) (pre : ∀ u, P' u → P u) :
    FixedPaid t B P' Q' bill :=
  FixedPaid.fromPlaced spec (fun hu st =>
    (f.placed (pre _ hu) (Grid.Link.steps (fun p => (eq p).symm) st)).congr eq)

theorem FixedPaid.recover {t A B P Q P' Q' fee bill}
    (f : FixedPaid t A P Q fee) (spec : Paid t B P' Q' bill) (pre : ∀ u, P' u → P u) :
    FixedPaid t B P' Q' bill := ⟨spec,fun u h => f.fixed u (pre u h)⟩

theorem FixedPaid.before {xs t A P Q S i j} (f : FixedPaid (seqs xs) A P Q i)
    (g : FixedPaid t A Q S j) : FixedPaid (SlideLink.before xs t) A P S (i+j) :=
  (f.seq g).changePre (fun pc => (Grid.Link.fragment_seq ..).trans (SlideLink.instructions xs t pc).symm)
    (SlideLink.paid xs t f.spec g.spec) (fun _ h => h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
