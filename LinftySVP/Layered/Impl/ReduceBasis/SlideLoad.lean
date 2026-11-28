import LinftySVP.Layered.Impl.ReduceBasis.SlideFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLoad
open Algorithm Structured Kit ArrayKernel SlideSteps MV

/-- The field number, destination register and logical value of one load.
Only the first two occur in the executable text. -/
structure Arg where
  slot : ℕ
  reg : R
  value : ℤ

def dests (args : List Arg) : Finset ℕ := (args.map (fun a => a.reg.val)).toFinset
def writes (args : List Arg) := insert 155 (dests args)
def code (args : List Arg) := seqs (args.map (fun a => SlideWorkspace.get a.slot a.reg))
def entry (fp : ℕ) (args : List Arg) (u : Memory) := u 3=(fp : ℤ) ∧ ∀ a∈args, u (fp+a.slot)=a.value
def exit (args : List Arg) (v : Memory) := ∀ a∈args, v a.reg.val=a.value

theorem run (fp : ℕ) (hp : 257<fp) (args : List Arg) (valid : ∀ a∈args, 10≤a.reg.val ∧ a.reg.val≠155)
    (fresh : (args.map (fun a => a.reg.val)).Nodup) :
    SlideSteps.Fragment (code args) (writes args) (entry fp args) (exit args) := by
  induction args with
  | nil => exact (SlideSwitch.skip _ _).weaken (fun _ h => h) (fun _ _ x hx => False.elim (List.not_mem_nil hx))
  | cons a rest ih =>
    have ah := valid a (by simp)
    have first := (SlideWorkspace.getPath (i := a.slot) (z := a.value) a.reg hp).weaken
      (P' := entry fp (a::rest)) (fun u h => ⟨h.1,h.2 a (by simp)⟩) (fun _ => id)
    have no : a.reg.val∉dests rest := by simpa [dests] using (List.nodup_cons.mp fresh).1
    let P (u : Memory) := entry fp rest u ∧ u a.reg.val=a.value
    have parked : SlideSteps.Fragment (SlideWorkspace.get a.slot a.reg) (writes (a::rest)) (entry fp (a::rest)) P := by
      apply SlideCount.retain first (by (intro i h; simp [writes,dests] at *; tauto))
      intro u v h fr val
      refine ⟨⟨(fr 3 (by simp; omega)).trans h.1,fun i hi => ?_⟩,val⟩
      have := a.reg.isLt
      exact (fr _ (by simp; omega)).trans (h.2 i (by simp [hi]))
    have tail := ih (fun x hx => valid x (by simp [hx])) (List.nodup_cons.mp fresh).2
    have use := tail.weaken (P' := P) (fun _ h => h.1) (fun _ => id)
    apply parked.seq
    apply SlideCount.retain use (by (intro i h; simp [writes,dests] at *; tauto))
    intro u v h fr out x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x; exact (fr _ (by simp [writes,no,ah.2])).trans h.2
    · exact out x mem

theorem continueWith (args : List Arg) {fp} (hp : 257<fp) (valid : ∀ a∈args, 10≤a.reg.val ∧ a.reg.val≠155)
    (fresh : (args.map (fun a => a.reg.val)).Nodup) (t : Text) (D : Finset ℕ) (incl : writes args⊆D)
    (P Q : Memory → Prop) (source : ∀ u, P u → entry fp args u)
    (stable : ∀ {u v}, SameOutside (writes args) u v → P u → P v)
    (tail : SlideSteps.Fragment t D (fun u => P u ∧ exit args u) Q) :
    SlideSteps.Fragment (args.foldr (fun a t => .seq (SlideWorkspace.get a.slot a.reg) t) t) D P Q := by
  induction args generalizing P with
  | nil => exact tail.weaken (fun m h => ⟨h,by intro _ a; contradiction⟩) (fun _ => id)
  | cons a rest ih =>
    have no : a.reg.val∉dests rest := by simpa [dests] using (List.nodup_cons.mp fresh).1
    have ah := valid a (by simp)
    have f := (SlideWorkspace.getPath (i := a.slot) (z := a.value) a.reg hp).weaken
      (P' := P) (fun u h => ⟨(source u h).1,(source u h).2 a (by simp)⟩) (fun _ => id)
    have af : ({155,a.reg.val} : Finset ℕ)⊆writes (a::rest) := by intro i h; simp [writes,dests] at *; tauto
    have bf : writes rest⊆writes (a::rest) := by intro i h; simp [writes,dests] at *; tauto
    let P' (u : Memory) := P u ∧ u a.reg.val=a.value
    have g : SlideSteps.Fragment (SlideWorkspace.get a.slot a.reg) D P P' :=
      SlideCount.retain f (af.trans incl) (fun _ _ h fr out => ⟨stable (fr.mono af) h,out⟩)
    apply g.seq
    apply ih (fun x hx => valid x (by simp [hx])) (List.nodup_cons.mp fresh).2 (bf.trans incl) P'
    · intro u h; exact ⟨(source u h.1).1,fun x hx => (source u h.1).2 x (by simp [hx])⟩
    · intro u v fr h
      exact ⟨stable (fr.mono bf) h.1,(fr _ (by simp [writes,no,ah.2])).trans h.2⟩
    · apply tail.weaken _ (fun _ => id)
      rintro u ⟨h,read⟩
      refine ⟨h.1,?_⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl|mem
      · exact h.2
      · exact read x mem

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLoad
