import LinftySVP.Layered.Impl.ReduceBasis.SlideWire

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDescriptors
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def bank := Finset.Ico 10 257
def emptyLayout : Layout Empty where
  addr := Empty.elim
  above k := nomatch k
  apart := fun {a} => a.elim

private theorem cover : Covers bank emptyLayout := by
  constructor
  · rintro (i|a|a)
    · have := i.high; have := i.reg.isLt; simp [bank,Layout.physical]; omega
    · exact a.elim
    · exact a.elim
  · intro i hi; simp [bank,temps,show ctl=256 from rfl] at *; omega

def Described (p m d : ℕ) (u : Memory) := ∀ i z, LLL.headers p m d i=some z → u i.reg.val=z
def Basic (p m d : ℕ) (u : Memory) := u 160=(m : ℤ) ∧ u 161=(d : ℤ) ∧ u 164=(p : ℤ)

theorem prepare (p m d : ℕ) : SlideSteps.Fragment LLL.prepare bank (Basic p m d) (Described p m d) := by
  let a : Grid Empty := Empty.elim
  let f : Invocation emptyLayout LLL.prepare (LLL.basicHeaders p m d) (LLL.headers p m d) a a :=
    fun bg => LLL.preparePath (emptyLayout.withBG bg) a p m d
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u h => ?_⟩
  obtain ⟨v,k,path,bd,fr,out⟩ := returnFrame emptyLayout cover f w u fit (SlideArray.entry emptyLayout _ _ _
    (SlideArray.heads _ h.1 h.2.1 h.2.2) (fun i => i.elim))
  exact ⟨v,k,path,bd,fr,fun i z hi => out _ _ (((emptyLayout.withBG (fun _ => none)).port _ a i).trans hi)⟩

def Source (fp mSlot dSlot pSlot m d p : ℕ) (u : Memory) :=
  u 3=(fp : ℤ) ∧ u (fp+mSlot)=(m : ℤ) ∧ u (fp+dSlot)=(d : ℤ) ∧ u (fp+pSlot)=(p : ℤ)

theorem basic (fp mSlot dSlot pSlot m d p : ℕ) (hp : 257<fp) :
    SlideSteps.Fragment (SlideWorkspace.basic mSlot dSlot pSlot) bank (Source fp mSlot dSlot pSlot m d p) (Basic p m d) := by
  let args : List SlideLoad.Arg := [⟨mSlot,160,m⟩,⟨dSlot,161,d⟩,⟨pSlot,164,p⟩]
  have valid : ∀ a∈args, 10 ≤ a.reg.val ∧ a.reg.val≠155 := by
    intro a h; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> norm_num
  have input : ∀ u, Source fp mSlot dSlot pSlot m d p u → SlideLoad.entry fp args u := by
    intro u h; refine ⟨h.1,?_⟩
    intro a ha; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  let f := (SlideLoad.run fp hp args valid (by simp [args])).weaken input (fun _ => id)
  have inc : SlideLoad.writes args⊆bank := by intro i h; simp [SlideLoad.writes,SlideLoad.dests,args,bank] at *; omega
  apply SlideCount.retain f inc
  intro u v _ _ h
  exact ⟨h _ (by simp [args] : (⟨mSlot,160,(m : ℤ)⟩ : SlideLoad.Arg)∈args),
    h _ (by simp [args] : (⟨dSlot,161,(d : ℤ)⟩ : SlideLoad.Arg)∈args),
    h _ (by simp [args] : (⟨pSlot,164,(p : ℤ)⟩ : SlideLoad.Arg)∈args)⟩

theorem layout (fp mSlot dSlot pSlot m d p : ℕ) (hp : 257<fp) :
    SlideSteps.Fragment (SlideWorkspace.layout mSlot dSlot pSlot) bank (Source fp mSlot dSlot pSlot m d p) (Described p m d) :=
  (basic fp mSlot dSlot pSlot m d p hp).seq (prepare p m d)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDescriptors
