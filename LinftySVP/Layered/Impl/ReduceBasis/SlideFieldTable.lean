import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameFootprint

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def table : List (ℕ × ℕ) → Store
  | [] => fun _ => none
  | (s,n)::xs => Put (table xs) s (n : ℤ)
def memoryFields (fp : ℕ) (xs : List (ℕ × ℕ)) := xs.map (fun (s,n) => field fp s n)

theorem readTable {fp} {u : Memory} (xs : List (ℕ × ℕ)) (data : SlideMemory.Known (memoryFields fp xs) u) :
    ∀ i z, table xs i=some z → u (fp+i)=z := by
  induction xs with
  | nil => intro i z h; contradiction
  | cons a xs ih =>
    rcases a with ⟨s,n⟩
    intro i z read
    by_cases eq : i=s
    · subst i
      obtain rfl : (n : ℤ)=z := by simpa [table,Put] using read
      exact (scalar_holds ..).mp data.1
    · exact ih data.2 i z (by simpa [table,Put,eq] using read)

theorem materialized {fp} (xs : List (ℕ × ℕ)) {s : Store} {u : Memory} (atFrame : At fp s u)
    (facts : ∀ a∈xs, s a.1=some (a.2 : ℤ)) : SlideMemory.Known (memoryFields fp xs) u := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    exact ⟨(scalar_holds ..).mpr (atFrame.values a.1 _ (facts a (by simp))),ih (fun x hx => facts x (by simp [hx]))⟩

theorem Action.fields (a : Action) (fp : ℕ) (hf : 257<fp) (xs ys : List (ℕ × ℕ)) (valid : a.ready (table xs))
    (given : ∀ b∈ys, (a.eval (table xs)) b.1=some (b.2 : ℤ)) :
    Rule a.text (actionArea a fp) (reg 3 fp::memoryFields fp xs) (reg 3 fp::memoryFields fp ys) := by
  apply (a.precise fp hf (table xs) valid).weaken
  · intro u h; exact ⟨(scalar_holds ..).mp h.1,hf,readTable xs h.2⟩
  · intro u h; exact ⟨(scalar_holds ..).mpr h.pointer,materialized ys h given⟩

/-- Widen only to the legal local slice used by numerical routines. The
parent's backlink and saved controls begin at offset 80. -/
theorem Action.localArea (a : Action) (fp : ℕ) (bounded : ∀ i∈SlideInstall.mask ∅ a, i<80) :
    actionArea a fp ⊆ SlideDescriptors.bank ∪ Finset.Ico fp (fp+80) := by
  intro i hi
  rcases Finset.mem_union.mp hi with r|mem
  · apply Finset.mem_union_left
    simp [regs,SlideDescriptors.bank,show ctl=256 from rfl] at *; omega
  · obtain ⟨n,src,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (bounded n src) _⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
