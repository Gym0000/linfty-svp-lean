import LinftySVP.Layered.Impl.ReduceBasis.SlideCalls
import LinftySVP.Layered.Impl.ReduceBasis.SlideSwitch

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel SlideSteps MV

/-- Only specified fields have to be initialized. -/
structure At (fp : ℕ) (fields : Store) (m : Memory) : Prop where
  pointer : m 3=(fp : ℤ)
  high : 257<fp
  values : ∀ i z, fields i=some z → m (fp+i)=z

def regs := Finset.Ico 140 156 ∪ {ctl}
def area (fp : ℕ) := regs ∪ Finset.Ico fp (fp+SlideCalls.frameWords)

theorem At.keep {fp h a b} (v : At fp h a) (fr : SameOutside regs a b) : At fp h b :=
  ⟨(fr 3 (by decide)).trans v.pointer,v.high,fun i z hz =>
    (fr _ (by have := v.high; simp [regs,show ctl=256 from rfl]; omega)).trans (v.values i z hz)⟩

theorem At.control {fp h m} (v : At fp h m) : At fp h (m.update ctl 1) :=
  v.keep ((SameOutside.refl regs m).update (by simp [regs]) 1)

theorem get {fp h i z} (r : R) (low : 140≤r.val) (high : r.val<155) (hi : 257<fp) (read : h i=some z) :
    SlideSteps.Fragment (SlideWorkspace.get i r) regs (At fp h) (fun m => At fp h m ∧ m r.val=z) := by
  have s := (SlideWorkspace.getPath (i := i) r hi).weaken (P' := At fp h)
    (fun _ h => ⟨h.pointer,h.values _ _ read⟩) (fun _ => id)
  have sub : ({155,r.val} : Finset ℕ)⊆regs := by intro j hj; simp [regs] at *; omega
  exact SlideCount.retain s sub (fun _ _ hm fr v => ⟨hm.keep (fr.mono sub),v⟩)

theorem put {fp h i z} (r : R) (diff : r.val≠155) (room : i<SlideCalls.frameWords) :
    SlideSteps.Fragment (SlideWorkspace.put i r) (area fp) (fun m => At fp h m ∧ m r.val=z) (At fp (Put h i z)) := by
  let P (m : Memory) := At fp h m ∧ m r.val=z
  have c := (SlideWorkspace.putPath (fp := fp) (i := i) r diff).weaken (P' := P)
    (fun _ h => ⟨h.1.pointer,h.2⟩) (fun _ => id)
  have sub : ({155,fp+i} : Finset ℕ)⊆area fp := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl|hv
    · exact Finset.mem_union_left _ (by simp [regs])
    · obtain rfl : j=fp+i := Finset.mem_singleton.mp hv
      exact Finset.mem_union_right _ (by simp [room])
  apply SlideCount.retain c sub
  intro a b h₀ fr value
  have hi := h₀.1.high
  refine ⟨(fr 3 (by simp; omega)).trans h₀.1.pointer,hi,?_⟩
  intro j y hit
  by_cases eq : j=i
  · subst j; exact value.trans (by simpa [Put] using hit)
  · exact (fr _ (by simp [eq]; omega)).trans (h₀.1.values _ _ (by simpa [Put,eq] using hit))

theorem loadKeep {fp h i z} (r : R) (lo : 140≤r.val) (hi : r.val<155) (hp : 257<fp) (read : h i=some z)
    (P : Memory → Prop) (stable : ∀ {m v}, SameOutside {155,r.val} m v → P m → P v) :
    SlideSteps.Fragment (SlideWorkspace.get i r) (area fp) (fun m => At fp h m ∧ P m)
      (fun m => At fp h m ∧ P m ∧ m r.val=z) := by
  have c := (SlideWorkspace.getPath (i := i) r hp).weaken (P' := fun m => At fp h m ∧ P m)
    (fun _ h => ⟨h.1.pointer,h.1.values _ _ read⟩) (fun _ => id)
  have sub : ({155,r.val} : Finset ℕ)⊆regs := by intro j hj; simp [regs] at *; omega
  apply SlideCount.retain c (sub.trans Finset.subset_union_left)
  exact fun m v h fr val => ⟨h.1.keep (fr.mono sub),stable fr h.2,val⟩

theorem set {fp h} (i : ℕ) (z : ℤ) (room : i<SlideCalls.frameWords) :
    SlideSteps.Fragment (SlideWorkspace.set i z) (area fp) (At fp h) (At fp (Put h i z)) := by
  let c := SlideSwitch.literal ({152} : Finset ℕ) 152 z (by decide) (At fp h)
  have sub : ({152} : Finset ℕ)⊆regs := by decide
  have init := SlideCount.retain c (sub.trans (Finset.subset_union_left (s₂ := Finset.Ico fp (fp+SlideCalls.frameWords))))
    (fun m v h fr val => And.intro (h.keep (fr.mono sub)) val)
  exact init.seq (put 152 (by decide) room)

theorem move {fp h} (dst src : ℕ) (z : ℤ) (hp : 257<fp) (read : h src=some z) (room : dst<SlideCalls.frameWords) :
    SlideSteps.Fragment (SlideWorkspace.move dst src) (area fp) (At fp h) (At fp (Put h dst z)) := by
  have load := SlideCount.retain (get 152 (by decide) (by decide) hp read)
    (Finset.subset_union_left (s₂ := Finset.Ico fp (fp+SlideCalls.frameWords))) (fun _ _ _ _ h => h)
  exact load.seq (put 152 (by decide) room)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
