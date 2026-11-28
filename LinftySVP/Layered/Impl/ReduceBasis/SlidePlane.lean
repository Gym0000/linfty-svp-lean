import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrices
import LinftySVP.Layered.Impl.ReduceBasis.MVPosition

/-! Two-dimensional tabulation in the frame ABI. Every cell is physically
written once. Earlier cells and the still-live read representation survive
each store, independently of initial contents of the output plane. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlane
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideMatrices (row col)

def table (p m d : ℕ) := Finset.Ico p (p+2*(m*d))
def locals := Finset.Ico 140 150
def region (p m d : ℕ) := SlideCount.scratch row ∪ SlideCount.scratch col ∪ locals ∪ table p m d
def writes (p : ℕ) := insert p (insert (p+1) (insert ctl locals))

structure Map (m d : ℕ) (p : ℕ) where
  word : Fin m → Fin d → ℕ
  above : 257<p
  lo : ∀ i j, p≤word i j
  hi : ∀ i j, word i j+1<p+2*(m*d)
  apart : ∀ i j r c, (i≠r ∨ j≠c) → word i j+1<word r c ∨ word r c+1<word i j

theorem paint {m d p} (l : Map m d p) (f : Mat m d) (P : Memory → Prop) (body : Text)
    (keep : ∀ {a b}, SameOutside (region p m d) a b → P a → P b)
    (dim : ∀ a, P a → a 160=(m : ℤ) ∧ a 161=(d : ℤ))
    (each : ∀ i j, SlideSteps.Fragment body (writes (l.word i j))
      (fun a => P a ∧ a 180=(i.val : ℤ) ∧ a 178=(j.val : ℤ)) (fun a => Rational.Pair a (l.word i j) (f i j))) :
    SlideSteps.Fragment (row.code (col.code body)) (region p m d) P
      (fun a => P a ∧ ∀ i j, Rational.Pair a (l.word i j) (f i j)) := by
  let D := region p m d
  let R (k : ℕ) (a : Memory) := P a ∧ ∀ i j, i.val<k → Rational.Pair a (l.word i j) (f i j)
  have rows : SlideCount.scratch row ⊆ D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have cols : SlideCount.scratch col ⊆ D :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have small (c : Counter) (i j) (h : c=row ∨ c=col) : l.word i j∉SlideCount.scratch c ∧ l.word i j+1∉SlideCount.scratch c := by
    have hi := l.above; have lo := l.lo i j
    rcases h with rfl|rfl <;> simp [SlideCount.scratch,row,col,Port.reg,show ctl=256 from rfl] <;> omega
  have rkeep {c : Counter} (hc : c=row ∨ c=col) (k : ℕ) {a b} (fr : SameOutside (SlideCount.scratch c) a b) (hr : R k a) : R k b := by
    have s : SlideCount.scratch c⊆D := hc.elim (fun eq => eq ▸ rows) (fun eq => eq ▸ cols)
    exact ⟨keep (fr.mono s) hr.1,fun i j h => MV.keepPair fr (small c i j hc).1 (small c i j hc).2 (hr.2 i j h)⟩
  have go := SlideCount.run row m D (col.code body) R rows (fun _ a h => (dim a h.1).1) (rkeep (Or.inl rfl)) (by
    intro i
    let I (k : ℕ) (a : Memory) := R i.val a ∧ a 180=(i.val : ℤ) ∧
      ∀ j, j.val<k → Rational.Pair a (l.word i j) (f i j)
    have loop := SlideCount.run col d D body I cols (fun _ a h => (dim a h.1.1).2) (by
      intro k a b fr h
      exact ⟨rkeep (Or.inr rfl) i.val fr h.1,(fr 180 (by decide)).trans h.2.1,fun j hj =>
        MV.keepPair fr (small col i j (Or.inr rfl)).1 (small col i j (Or.inr rfl)).2 (h.2.2 j hj)⟩) (by
      intro j
      let S := writes (l.word i j)
      have high := l.above; have lo := l.lo i j; have hi := l.hi i j
      have sub : S⊆D := by
        intro t h
        simp only [S,writes,Finset.mem_insert] at h
        rcases h with rfl|rfl|rfl|h
        · exact Finset.mem_union_right _ (by simp [table]; omega)
        · exact Finset.mem_union_right _ (by simp [table]; omega)
        · exact rows (by simp [SlideCount.scratch])
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      have saved (r c) (ne : r≠i ∨ c≠j) : l.word r c∉S ∧ l.word r c+1∉S := by
        have sep := l.apart r c i j ne
        have low := l.lo r c
        simp [S,writes,locals,show ctl=256 from rfl]; omega
      let pre (a : Memory) := I j.val a ∧ SlideCount.head col d j.val a
      have cell := (each i j).weaken (P' := pre) (fun _ h => ⟨h.1.1.1,h.1.2.1,h.2.1⟩) (fun _ h => h)
      apply SlideCount.retain cell sub
      intro a b h fr out
      refine ⟨⟨⟨keep (fr.mono sub) h.1.1.1,?_⟩,(fr 180 (by simp [writes,locals,show ctl=256 from rfl]; omega)).trans h.1.2.1,?_⟩,
        (fr 178 (by simp [writes,locals,show ctl=256 from rfl]; omega)).trans h.2.1⟩
      · intro r c lt
        have sep := saved r c (Or.inl (by rintro rfl; omega))
        exact MV.keepPair fr sep.1 sep.2 (h.1.1.2 r c lt)
      · intro c le; by_cases eq : c=j
        · subst c; exact out
        · have ne : c.val≠j.val := fun e => eq (Fin.ext e)
          have sep := saved i c (Or.inr eq)
          exact MV.keepPair fr sep.1 sep.2 (h.1.2.2 c (by omega)))
    apply loop.weaken
    · intro a h; exact ⟨h.1,h.2.1,by simp⟩
    · intro a h
      refine ⟨⟨h.1.1,?_⟩,h.2.1⟩
      intro r c lt
      by_cases eq : r=i
      · subst r; exact h.2.2 c c.isLt
      · have ne : r.val≠i.val := fun e => eq (Fin.ext e)
        exact h.1.2 r c (by omega))
  exact go.weaken (fun _ h => ⟨h,by simp⟩) (fun a h => ⟨h.1,fun i j => h.2 i j i.isLt⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlane
