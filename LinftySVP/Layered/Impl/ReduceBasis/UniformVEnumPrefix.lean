import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumSlots
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVector

/-! A counted writer may inspect its original input outside the already
written prefix. The prefix frame is retained for each actual completion. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def PrefixFrame (P : Memory → Prop) (D : Finset ℕ) (v : Memory) : Prop :=
  ∃ u, P u ∧ SameOutside D u v

theorem prefixTimes (i k len : R) (body : Text) (n : ℕ) (P : Memory → Prop)
    (areas : ℕ → Finset ℕ) (cell : Fin n → Finset ℕ) (W : Finset ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (ih : 46 < i.val) (kh : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W)
    (cursor : ∀ j, cursors i k⊆areas j) (inc : ∀ j : Fin n, areas j.val⊆areas (j.val+1))
    (next : ∀ j : Fin n, cell j⊆areas (j.val+1)) (scope : ∀ j, cell j⊆W)
    (start : ∀ u, P u → u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1)
    (step : ∀ j : Fin n, Fragment body (cell j)
      (fun u => PrefixFrame P (areas j.val) u ∧ u i.val=(j.val : ℤ)) (fun _ => True)) :
    Fragment (times i k len body) (cursors i k ∪ W) P (fun _ => True) := by
  let I (j : ℕ) := PrefixFrame P (areas j)
  have stable j {a b : Memory} (fr : SameOutside (cursors i k) a b) (h : I j a) : I j b := by
    obtain ⟨u,h,old⟩ := h
    exact ⟨u,h,old.trans (fr.mono (cursor j))⟩
  have bodyRun (j : Fin n) : Fragment body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1)) := by
    apply SlideCount.retain ((step j).weaken (fun _ h => ⟨h.1,h.2.1⟩) (fun _ => id)) (scope j)
    intro a b h fr _
    obtain ⟨u,h,old⟩ := h.1
    exact ⟨u,h,(old.mono (inc j)).trans (fr.mono (next j))⟩
  exact (UniformSupport.times i k len body n I W ik il ih kh fi fk fo (fun j _ _ => stable j) bodyRun).weaken
    (fun u h => ⟨⟨u,h,SameOutside.refl _ _⟩,start u h⟩) (fun _ _ => trivial)

theorem vectorWriter {d : ℕ} (p : ℕ) (hp : 257<p) (body : Text) (P Q : Memory → Prop)
    (init : ∀ a, P a → a rank.val=(d : ℤ) ∧ Literals a)
    (row : ∀ i : Fin d, Fragment body (insert (p+i.val) vecBodyTemps)
      (fun a => PrefixFrame P (vecTemps ∪ words p i.val) a ∧ a 116=(i.val : ℤ)) (fun _ => True))
    (spec : SlideMemory.PhysicalRule (times 116 117 rank body) (vecTemps ∪ words p d) P Q) :
    Fragment (times 116 117 rank body) (vecTemps ∪ words p d) P Q := by
  let W := vecBodyTemps ∪ words p d
  have free (k : ℕ) (h : k=116 ∨ k=117 ∨ k=45) : k∉W := by
    rcases h with rfl|rfl|rfl <;> simp [W,vecBodyTemps,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  have next (j : Fin d) : insert (p+j.val) vecBodyTemps⊆vecTemps ∪ words p (j.val+1) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|h
    · apply Finset.mem_union_right; simp [words]
    · exact Finset.mem_union_left _ (((Finset.erase_subset ..).trans (Finset.erase_subset ..)) h)
  have scope (j : Fin d) : insert (p+j.val) vecBodyTemps⊆W := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|h
    · apply Finset.mem_union_right; simp [words,j.isLt]
    · exact Finset.mem_union_left _ h
  have f := prefixTimes 116 117 rank body d P (fun k => vecTemps ∪ words p k)
    (fun j => insert (p+j.val) vecBodyTemps) W (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp))
    (fun _ => (show cursors 116 117⊆vecTemps by decide).trans Finset.subset_union_left)
    (fun j => Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico le_rfl (by omega))) next scope
    (fun a h => ⟨(init a h).1,(init a h).2.1,(init a h).2.2.1⟩) row
  exact (UniformPreparedPick.both f spec).weaken (fun _ => id) (fun _ h => h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
