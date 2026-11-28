import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallLayout

/-! Entry of the actual install program through its returned compact
completion. Untouched frame words and the coefficient vector may be parked
below the numerical workspace. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (At Action)

def Data {d} (z : Coeff d) (p : ℕ) (m : Memory) := ∀ i, m (p+i.val)=z i
def Local (h : Store) := ∀ i z, h i=some z → i < SlideCalls.frameWords

theorem completion {d} (z : Coeff d) (zp cp : ℕ) (hp : 257 < zp) (sep : zp+d ≤ cp) :
    Paid Completion.code (Completion.writes cp d)
      (fun m => m 50=(d : ℤ) ∧ m 51=(zp : ℤ) ∧ m 52=(cp : ℤ) ∧ Data z zp m)
      (fun v => Columns.Stored v cp (C5.completion z)) (Completion.stepBound d (Completion.magnitude z).size) := by
  let b : Budget := ⟨Completion.stepBound d (Completion.magnitude z).size,cp+d*d,Completion.requiredWidth d (Completion.magnitude z)⟩
  refine ⟨b,fun w fit u h => ?_⟩
  let l : Completion.Layout w d := ⟨zp,cp,hp,sep,fit.1⟩
  obtain ⟨v,j,st,bd,fr,_,out⟩ := Completion.run l z ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩ fit.2
  exact ⟨v,j,st,bd,fr,out⟩

def control (fp cp d : ℕ) := SlideFrame.area fp ∪ Finset.Ico 10 257 ∪ Finset.Ico cp (cp+d*d)

private theorem bankRead {fp i : ℕ} {z : ℤ} (r : R) (hi : 257 < fp) (rh : 10 ≤ r.val) (P : Memory → Prop)
    (pre : ∀ u, P u → u 3=(fp : ℤ) ∧ u (fp+i)=z)
    (park : ∀ {a b}, SameOutside {155,r.val} a b → P a → P b) :
    SlideSteps.Fragment (SlideWorkspace.get i r) (Finset.Ico 10 257) P (fun m => P m ∧ m r.val=z) := by
  have fr := (SlideWorkspace.getPath r hi).weaken pre (fun _ => id)
  have sub : ({155,r.val} : Finset ℕ)⊆Finset.Ico 10 257 := by
    intro j h; have := r.isLt; simp at *; omega
  exact SlideCount.retain fr sub (fun a b h f out => ⟨park f h,out⟩)

theorem core {fp d zp cp} (hp : 257 < fp) (h : Store) (z : Coeff d) (closed : Local h)
    (vecAt : fp+SlideCalls.frameWords ≤ zp) (afterVec : zp+d ≤ cp)
    (rank : h 1=some (d : ℤ)) (vec : h 4=some (zp : ℤ)) (mat : h 19=some (cp : ℤ)) :
    SlideSteps.Fragment (seqs [SlideWorkspace.get 1 50,SlideWorkspace.get 4 51,SlideWorkspace.get 19 52,Completion.code])
      (control fp cp d) (fun m => At fp h m ∧ Data z zp m)
      (fun v => At fp h v ∧ Data z zp v ∧ Columns.Stored v cp (C5.completion z)) := by
  let P (u : Memory) := At fp h u ∧ Data z zp u
  let D := control fp cp d
  have hz : 257 < zp := by dsimp [SlideCalls.frameWords] at vecAt; omega
  have sub : Finset.Ico 10 257⊆D := Finset.subset_union_right.trans Finset.subset_union_left
  have keep {a b : Memory} (fr : SameOutside (Finset.Ico 10 257) a b) (h₀ : P a) : P b := by
    refine ⟨⟨(fr 3 (by decide)).trans h₀.1.pointer,hp,fun i y hy =>
      (fr _ (by simp; omega)).trans (h₀.1.values i y hy)⟩,fun i => (fr _ (by simp; omega)).trans (h₀.2 i)⟩
  have cc : ({155,52} : Finset ℕ)⊆Finset.Ico 10 257 := by decide
  have loadD := bankRead 50 hp (by decide) P (fun u h₀ => ⟨h₀.1.pointer,h₀.1.values 1 _ rank⟩)
    (fun f => keep (f.mono (by decide)))
  let P₁ (u : Memory) := P u ∧ u 50=(d : ℤ)
  let P₂ (u : Memory) := P₁ u ∧ u 51=(zp : ℤ)
  let P₃ (u : Memory) := P₂ u ∧ u 52=(cp : ℤ)
  have loadZ := bankRead 51 hp (by decide) P₁ (fun u h₀ => ⟨h₀.1.1.pointer,h₀.1.1.values 4 _ vec⟩)
    (fun f h₀ => ⟨keep (f.mono (by decide)) h₀.1,(f 50 (by decide)).trans h₀.2⟩)
  have loadC := bankRead 52 hp (by decide) P₂ (fun u h₀ => ⟨h₀.1.1.1.pointer,h₀.1.1.1.values 19 _ mat⟩)
    (fun f h₀ => ⟨⟨keep (f.mono cc) h₀.1.1,(f 50 (by decide)).trans h₀.1.2⟩,(f 51 (by decide)).trans h₀.2⟩)
  have region : Completion.writes cp d⊆D := by
    intro i hi; simp [D,control,Completion.writes,show ctl=256 from rfl] at *; omega
  have complete : SlideSteps.Fragment Completion.code D P₃ (fun v => At fp h v ∧ Data z zp v ∧ Columns.Stored v cp (C5.completion z)) := by
    obtain ⟨b,run⟩ := completion z zp cp hz afterVec
    let bound := {b with steps := Completion.stepBound d (Completion.magnitude z).size}
    refine ⟨bound,fun w fit u hu => ?_⟩
    obtain ⟨v,j,st,bd,fr,out⟩ := run w fit u ⟨hu.1.1.2,hu.1.2,hu.2,hu.1.1.1.2⟩
    have bank (i : ℕ) (lo : 257 < i) (upper : i < cp) : v i=u i := fr _ (by
      simp [Completion.writes,show ctl=256 from rfl]; omega)
    refine ⟨v,j,st,bd,fr.mono region,⟨(fr 3 (by simp [Completion.writes,show ctl=256 from rfl]; omega)).trans hu.1.1.1.1.pointer,hp,?_⟩,?_,out⟩
    · intro i y hit; have := closed _ _ hit
      exact (bank _ (by omega) (by omega)).trans (hu.1.1.1.1.values _ _ hit)
    · intro i; exact (bank _ (by omega) (by have := i.isLt; omega)).trans (hu.1.1.1.2 i)
  exact (SlideCount.retain loadD sub (fun _ _ _ _ hit => hit)).seq
    ((SlideCount.retain loadZ sub (fun _ _ _ _ hit => hit)).seq ((SlideCount.retain loadC sub (fun _ _ _ _ hit => hit)).seq
      (complete.seq (SlideSwitch.skip _ _))))

def prefixCode := allocations.foldr (fun a t => .seq a.text t)
  (seqs [SlideWorkspace.get 1 50,SlideWorkspace.get 4 51,SlideWorkspace.get 19 52,Completion.code])

theorem prefixPath {fp m d zp top : ℕ} (hp : 257 < fp) (h : Store) (z : Coeff d)
    (localOut : Local ((SlideFrame.actions allocations).eval h)) (vecBelow : fp+SlideCalls.frameWords ≤ zp)
    (topAbove : zp+d ≤ top) (rows : h 0=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (vec : h 4=some (zp : ℤ)) (space : h 11=some (top : ℤ)) :
    SlideSteps.Fragment prefixCode (control fp top d) (fun u => At fp h u ∧ Data z zp u)
      (fun v => At fp ((SlideFrame.actions allocations).eval h) v ∧ Data z zp v ∧ Columns.Stored v top (C5.completion z)) := by
  have addr := addresses m d top rows rank space
  apply prepend allocations hp h (allocationReady m d top rows rank space) _ (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro a b fr hd i
    apply (fr (zp+i.val) ?_).trans (hd i)
    simp [SlideFrame.area,SlideFrame.regs,show ctl=256 from rfl]; omega
  · exact core hp _ z localOut vecBelow topAbove addr.2.1 (addr.2.2.1.trans vec) addr.2.2.2.2.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
