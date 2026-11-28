import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelAccess
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitPrefixTransferV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort

/-- Only the source controls and the allocated short page constrain completions
at the two joins. The same page contains the descriptors and rational payloads. -/
def entryCells (base top : ℕ) := Finset.Ico 3 10 ∪ Finset.Ico base top

set_option hygiene false in local macro "protected_cells " lay:ident : tactic => `(tactic| (
  simp only [entryCells,Finset.mem_union,Finset.mem_Ico] at free
  simp only [openingOut,live,sourceWords,fixedFields,Low.regs,low,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
  repeat' apply And.intro
  all_goals first | apply (park_scalar ..).mpr | (intro i; have := i.isLt)
  all_goals simp only [SlideMemory.change,SlideMemory.basis,Finset.mem_singleton] at *
  all_goals short_layout $lay))

private theorem openingCells {m d k qs} (l : Layout m d k qs) (D : Mat m d) {key top : ℕ}
    (room : l.work+96 ≤ top) (free : key∉entryCells l.fp top) :
    Safe {key} (openingOut l D) := by
  protected_cells l

private theorem liveCells {m d k qs} (l : Layout m d k qs) (D : Mat m d) (r : C5.Run (Change d))
    {key top : ℕ} (room : l.work+96 ≤ top) (free : key∉entryCells l.fp top) :
    Safe {key} (live l low D r) := by
  protected_cells l

theorem updateOpening {m d k qs} (l : Layout m d k qs) (D : Mat m d) {u : Memory} (h : Known (openingOut l D) u)
    {key top : ℕ} (room : l.work+96 ≤ top) (free : key∉entryCells l.fp top) (z : ℤ) :
    Known (openingOut l D) (u.update key z) :=
  transport (openingCells l D room free) (SameOutside.update_singleton u key z) h

theorem updateHistory {m d k qs} (l : Layout m d k qs) (D : Mat m d) (r : C5.Run (Change d)) {u : Memory}
    (h : WithHistory l (live l low D r) qs u) {key top : ℕ} (room : l.work+96 ≤ top)
    (free : key∉entryCells l.fp top) (z : ℤ) :
    WithHistory l (live l low D r) qs (u.update key z) := by
  have fr := SameOutside.update_singleton u key z
  refine ⟨transport (liveCells l D r room free) fr h.1,SlideDurable.keep fr ?_ h.2⟩
  intro i hi
  simp only [entryCells,Finset.mem_union,Finset.mem_Ico] at free
  simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
  simp only [Finset.mem_singleton]
  short_layout l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
