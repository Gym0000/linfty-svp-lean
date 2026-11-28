import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (At)
local notation "Bank" => SlideDescriptors.bank

def ledgerWrites (fp : ℕ) := Bank ∪ {fp+12,fp+13}
def ledgerInputs (fp old pk ops peak : ℕ) := [reg 3 fp,field fp 12 old,field fp 13 pk,reg 216 ops,reg 217 peak]

/-- The two physical updates have a precise footprint, including when the old
maximum wins and there is no store into the peak field. -/
theorem ledgerRule (fp old pk ops peak : ℕ) (hp : 257<fp) :
    Rule (SlideWorkspace.collect 12 13) (ledgerWrites fp) (ledgerInputs fp old pk ops peak)
      [field fp 12 (old+ops),field fp 13 (max pk peak)] := by
  let h := Put (Put (fun _ => none) 12 (old : ℤ)) 13 (pk : ℤ)
  let f := SlideFrame.collect hp h old pk ops peak rfl rfl
  obtain ⟨b,go⟩ := f
  refine ⟨b,fun w fit u pre => ?_⟩
  simp only [ledgerInputs,known_cons,known_nil,reg,field,scalar_holds,and_true] at pre
  obtain ⟨ptr,base,mx,child,big⟩ := pre
  have h0 : At fp h u := by
    refine ⟨ptr,hp,?_⟩
    intro i z hz
    by_cases a : i=13
    · subst i; exact mx.trans (by simpa [h,Put] using hz)
    by_cases a' : i=12
    · subst i; exact base.trans (by simpa [h,Put] using hz)
    · simp [h,Put,a,a'] at hz
  obtain ⟨v,j,st,bd,fr,out⟩ := go w fit u ⟨h0,child,big⟩
  let allFields : Store := fun i => some (u (fp+i))
  have full : At fp allFields u := ⟨ptr,hp,fun _ _ hz => Option.some.inj hz⟩
  obtain ⟨b',go'⟩ := SlideFrame.collect hp allFields old pk ops peak (congrArg some base) (congrArg some mx)
  obtain ⟨v',_,other,_,_,back⟩ := go' b'.window b'.fits_window u ⟨full,child,big⟩
  refine ⟨v,j,st,bd,?_,?_⟩
  · intro i hi
    by_cases frame : i∈Finset.Ico fp (fp+SlideCalls.frameWords)
    · have hx := (Finset.mem_Ico.mp frame).1
      have e : fp+(i-fp)=i := by omega
      have a : i-fp≠12 := by simp [ledgerWrites] at hi; omega
      have b : i-fp≠13 := by simp [ledgerWrites] at hi; omega
      have rd := back.values (i-fp) (u i) (by simp [allFields,Put,a,b,e])
      exact (uniqueMemory st other) ▸ (by simpa [e] using rd : v' i=u i)
    · exact fr _ (by
        simp only [SlideFrame.area,Finset.mem_union,not_or] ; refine ⟨?_,frame⟩
        simp [ledgerWrites,SlideDescriptors.bank] at hi
        simp [SlideFrame.regs,show ctl=256 from rfl]; omega)
  · simp only [known_cons,known_nil,and_true,field,scalar_holds]
    exact ⟨out.values 12 _ rfl,out.values 13 _ rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
