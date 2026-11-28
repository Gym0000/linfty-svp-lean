import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCode
import LinftySVP.Layered.Impl.ReduceBasis.SlideProgram

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel MV SlideSteps
open SlideFrame (Action At Bin number present)

/-- Static initialized-field analysis of the frame operations. It never
examines the contents or a result of any represented numerical call. -/
def mask (S : Finset ℕ) : Action → Finset ℕ
  | .skip => S
  | .literal i _ | .copy i _ | .binary _ i _ _ => insert i S
  | .seq a b => mask (mask S a) b

def enabled (S : Finset ℕ) : Action → Bool
  | .skip => true
  | .literal i _ => decide (i<SlideCalls.frameWords)
  | .copy i j => decide (i<SlideCalls.frameWords ∧ j∈S)
  | .binary _ i j k => decide (i<SlideCalls.frameWords ∧ j∈S ∧ k∈S)
  | .seq a b => enabled S a && enabled (mask S a) b

def Knows (h : Store) (S : Finset ℕ) := ∀ i∈S, present h i

private theorem knowsPut {h S} (old : Knows h S) (i n : ℕ) : Knows (Put h i n) (insert i S) := by
  intro j mem
  by_cases eq : j=i
  · subst j; simp [present,number,Put]
  · have stored := old j ((Finset.mem_insert.mp mem).resolve_left eq)
    simpa [present,number,Put,eq] using stored

theorem initialized (a : Action) (S : Finset ℕ) (h : Store) (s : Knows h S) (ok : enabled S a=true) :
    a.ready h ∧ Knows (a.eval h) (mask S a) := by
  induction a generalizing S h with
  | skip => exact ⟨trivial,s⟩
  | literal i n => exact ⟨(of_decide_eq_true ok : i<SlideCalls.frameWords),knowsPut s i n⟩
  | copy i j =>
    obtain ⟨room,mem⟩ : i<SlideCalls.frameWords ∧ j∈S := of_decide_eq_true ok
    exact ⟨⟨room,s j mem⟩,knowsPut s i _⟩
  | binary op i j k =>
    obtain ⟨room,mj,mk⟩ : i<SlideCalls.frameWords ∧ j∈S ∧ k∈S := of_decide_eq_true ok
    exact ⟨⟨room,s j mj,s k mk⟩,knowsPut s i _⟩
  | seq a b ia ib =>
    obtain ⟨oa,ob⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,after⟩ := ia _ _ s oa
    obtain ⟨hb,ret⟩ := ib _ _ after ob
    exact ⟨⟨ha,hb⟩,ret⟩

def allocations : List Action := [
  SlideFrame.beginAction,.binary .sub 18 1 41,SlideFrame.compactSquare 19 1,SlideFrame.matrix 20 1 1,
  SlideFrame.matrix 21 0 1,SlideFrame.matrix 22 0 18,SlideFrame.matrix 23 18 18,SlideFrame.matrix 24 1 1]
def initializedFields : Finset ℕ := {0,1,11}

theorem allocationReady {h : Store} (m d top : ℕ) (rows : h 0=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (next : h 11=some (top : ℤ)) : (SlideFrame.actions allocations).ready h := by
  apply (initialized _ initializedFields h ?_ (by decide)).1
  intro i hi; simp [initializedFields] at hi
  rcases hi with rfl|rfl|rfl
  · exact SlideFrame.present_nat rows
  · exact SlideFrame.present_nat rank
  · exact SlideFrame.present_nat next

def bufferStart (top m d : ℕ) : ℕ :=
  top+d*d+2*(d*d)+2*(m*d)+2*(m*(d-1))+2*((d-1)*(d-1))+2*(d*d)

theorem addresses {h : Store} (m d top : ℕ) (rows : h 0=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (next : h 11=some (top : ℤ)) :
    let f := (SlideFrame.actions allocations).eval h
    f 0=some (m : ℤ) ∧ f 1=some (d : ℤ) ∧ f 4=h 4 ∧ f 18=some ((d-1 : ℕ) : ℤ) ∧
    f 19=some (top : ℤ) ∧ f 20=some ((top+d*d : ℕ) : ℤ) ∧ f 11=some (bufferStart top m d : ℤ) := by
  simp [allocations,SlideFrame.actions,SlideFrame.beginAction,SlideFrame.matrix,SlideFrame.compactSquare,
    SlideFrame.allocate,Action.eval,Put,Bin.natValue,number,rows,rank,next,bufferStart]
  simp (disch := positivity) only [max_eq_left, true_and, and_self]

theorem prepend (xs : List Action) {fp} (hp : 257<fp) (h : Store) (ok : (SlideFrame.actions xs).ready h)
    (D : Finset ℕ) (inc : SlideFrame.area fp⊆D) (F Q : Memory → Prop)
    (stable : ∀ {a b}, SameOutside (SlideFrame.area fp) a b → F a → F b) (t : Text)
    (tail : SlideSteps.Fragment t D (fun u => At fp ((SlideFrame.actions xs).eval h) u ∧ F u) Q) :
    SlideSteps.Fragment (xs.foldr (fun a t => .seq a.text t) t) D (fun u => At fp h u ∧ F u) Q := by
  induction xs generalizing h with
  | nil => exact tail
  | cons x xs ih =>
    let start := (x.run fp hp _ ok.1).frame F stable
    exact (SlideCount.retain start inc (fun _ _ _ _ a => a)).seq (ih _ ok.2 tail)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
