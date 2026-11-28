import LinftySVP.Layered.Impl.ReduceBasis.SlideNestedStart

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private theorem sameNumber {h full : Store} {i : ℕ} (inc : Included h full) (valid : present h i) :
    number full i=number h i ∧ present full i := by
  have e := inc i _ valid
  have eq : number full i=number h i := by
    change ((full i).getD 0).toNat=number h i
    rw [e]; exact Int.toNat_natCast _
  exact ⟨eq,by unfold present; rwa [eq]⟩

private theorem putInc {h full : Store} (inc : Included h full) (i : ℕ) (n : ℤ) :
    Included (Put h i n) (Put full i n) := by
  intro j z hz
  by_cases eq : j=i
  · simpa [Put,eq] using hz
  · simpa [Put,eq] using inc j z (by simpa [Put,eq] using hz)

private theorem readyExtend (a : Action) (h full : Store) (inc : Included h full) (ok : a.ready h) :
    a.ready full ∧ Included (a.eval h) (a.eval full) := by
  induction a generalizing h full with
  | skip => exact ⟨trivial,inc⟩
  | literal i n => exact ⟨ok,putInc inc i n⟩
  | copy i j =>
    obtain ⟨num,known⟩ := sameNumber inc ok.2
    exact ⟨⟨ok.1,known⟩,by simpa only [Action.eval,num] using putInc inc i (number h j)⟩
  | binary op i j k =>
    obtain ⟨num,known⟩ := sameNumber inc ok.2.1
    obtain ⟨num',known'⟩ := sameNumber inc ok.2.2
    exact ⟨⟨ok.1,known,known'⟩,by simpa only [Action.eval,num,num'] using putInc inc i (op.natValue (number h j) (number h k))⟩
  | seq a b ia ib =>
    obtain ⟨ok₁,inc₁⟩ := ia h full inc ok.1
    obtain ⟨ok₂,inc₂⟩ := ib _ _ inc₁ ok.2
    exact ⟨⟨ok₁,ok₂⟩,inc₂⟩

private theorem maskGrows (a : Action) (s : Finset ℕ) : s⊆SlideInstall.mask s a := by
  induction a generalizing s with
  | skip => exact fun _ h => h
  | literal | copy | binary => exact Finset.subset_insert ..
  | seq a b ia ib => exact (ia _).trans (ib _)

private theorem untouched (a : Action) (s : Finset ℕ) (h : Store) {j : ℕ} (miss : j∉SlideInstall.mask s a) :
    a.eval h j=h j := by
  induction a generalizing s h with
  | skip => rfl
  | literal | copy | binary =>
    simp only [SlideInstall.mask,Finset.mem_insert,not_or] at miss
    simp [Action.eval,Put,miss.1]
  | seq a b ia ib =>
    exact (ib (SlideInstall.mask s a) _ miss).trans (ia s h (fun hit => miss (maskGrows b _ hit)))

def actionArea (a : Action) (fp : ℕ) := regs ∪ (SlideInstall.mask ∅ a).image (fp+·)

/-- A layout prefix only touches its listed destinations. Dirty words in the
rest of this frame include the caller backlink and the saved controls. -/
theorem Action.precise (a : Action) (fp : ℕ) (hf : 257<fp) (h : Store) (ok : a.ready h) :
    SlideSteps.Fragment a.text (actionArea a fp) (At fp h) (At fp (a.eval h)) := by
  obtain ⟨b,run⟩ := a.run fp hf h ok
  refine ⟨b,fun w fit u hu => ?_⟩
  obtain ⟨v,j,st,bd,fr,out⟩ := run w fit u hu
  let full : Store := fun i => some (u (fp+i))
  have total : At fp full u := ⟨hu.pointer,hf,fun _ _ hit => Option.some.inj hit⟩
  have inc : Included h full := fun i z hit => congrArg some (hu.values i z hit)
  obtain ⟨b',run'⟩ := a.run fp hf full (readyExtend a h full inc ok).1
  obtain ⟨v',_,st',_,_,out'⟩ := run' b'.window b'.fits_window u total
  refine ⟨v,j,st,bd,?_,out⟩
  intro i miss
  by_cases below : i<fp
  · apply fr
    have direct : i∉regs := fun e => miss (Finset.mem_union_left _ e)
    simp [area,direct]; omega
  · let f := i-fp
    have addr : fp+f=i := by dsimp [f]; omega
    have free : f∉SlideInstall.mask ∅ a := fun hit => miss (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hit,addr⟩))
    have old := out'.values f (u i) (by rw [untouched a ∅ full free]; simp [full,addr])
    simpa only [uniqueMemory st st',addr] using old

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
