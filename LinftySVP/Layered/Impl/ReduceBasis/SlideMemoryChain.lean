import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryOps
import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

inductive Journal where
  | entry (inputs : List Slice)
  | write (previous : Journal) (area : Finset ℕ) (outputs : List Slice)

def Journal.Has : Journal → Slice → Prop
  | .entry xs,x => x∈xs
  | .write before D xs,x => x∈xs ∨ Parked D x ∧ before.Has x

def Journal.At (j : Journal) (u : Memory) := ∀ x, j.Has x → x.Holds u
def Journal.Reads (j : Journal) (xs : List Slice) := ∀ x∈xs, j.Has x

theorem Journal.read {j xs u} (all : Journal.At j u) (needs : j.Reads xs) : Known xs u := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨all _ (needs x (by simp)),ih (fun a h => needs a (by simp [h]))⟩

theorem Journal.record {j u v D xs} (before : Journal.At j u) (fr : SameOutside D u v) (out : Known xs v) :
    (j.write D xs).At v := by
  intro x h
  rcases h with hit|⟨safe,prev⟩
  · exact known_of_mem out hit
  · exact fun i => (fr _ (safe i)).trans (before _ prev i)

theorem beginRule {t E xs ys} (run : SlideSteps.Fragment t E (Journal.At (.entry xs)) (Known ys)) :
    Rule t E xs ys := run.weaken (fun _ h _ hx => known_of_mem h hx) (fun _ => id)

theorem advance {t rest D E needs outputs j Q} (r : Rule t D needs outputs) (read : Journal.Reads j needs) (inc : D ⊆ E)
    (next : SlideSteps.Fragment rest E (Journal.At (j.write D outputs)) Q) :
    SlideSteps.Fragment (.seq t rest) E j.At Q :=
  (SlideCount.retain (Fragment.weaken r (P' := j.At) (fun _ h => Journal.read h read) (fun _ => id)) inc
    (fun _ _ h f out => Journal.record h f out)).seq next

theorem advanceList {ts rest D E needs outputs j Q} (r : Rule (seqs ts) D needs outputs) (read : Journal.Reads j needs)
    (inc : D ⊆ E) (next : SlideSteps.Fragment rest E (Journal.At (j.write D outputs)) Q) :
    SlideSteps.Fragment (SlideLink.before ts rest) E j.At Q :=
  SlideTidyFrame.seqBefore ts rest
    (SlideCount.retain (Fragment.weaken r (P' := j.At) (fun _ h => Journal.read h read) (fun _ => id)) inc
      (fun _ _ h f out => Journal.record h f out)) next

theorem finishRule {j E xs} (read : Journal.Reads j xs) : SlideSteps.Fragment .skip E j.At (Known xs) :=
  (SlideSwitch.skip _ _).weaken (fun _ h => Journal.read h read) (fun _ => id)

theorem atEntry {xs x} (hit : x∈xs) : (Journal.entry xs).Has x := hit
theorem latest {j D xs x} (hit : x∈xs) : (Journal.write j D xs).Has x := Or.inl hit
theorem earlier {j D xs x} (h : Parked D x) (hit : Journal.Has j x) : (j.write D xs).Has x := Or.inr ⟨h,hit⟩
theorem readsNil (j : Journal) : j.Reads [] := by simp [Journal.Reads]
theorem readsCons {j x xs} (h : Journal.Has j x) (hs : j.Reads xs) : j.Reads (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl|mem
  · exact h
  · exact hs y mem

theorem park_plane {p m d} (B : Mat m d) {D : Finset ℕ}
    (safe : ∀ i, p ≤ i → i<p+2*(m*d) → i∉D) : Parked D (basis p B) :=
  fun i => safe _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
