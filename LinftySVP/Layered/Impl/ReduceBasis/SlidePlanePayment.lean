import LinftySVP.Layered.Impl.ReduceBasis.SlideTransferPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlane
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideMatrices (row col)

/-- A uniform cell bound pays for the two actual layout counters and each
selected store, including the guards on empty planes. -/
theorem paintPaid {m d p} (l : Map m d p) (f : Mat m d) (P : Memory → Prop) (body : Text) (cost : ℕ)
    (price : SlideStraightCost.price body=some cost)
    (keep : ∀ {a b}, SameOutside (region p m d) a b → P a → P b)
    (dim : ∀ a, P a → a 160=(m : ℤ) ∧ a 161=(d : ℤ))
    (each : ∀ i j, SlideSteps.Fragment body (writes (l.word i j))
      (fun a => P a ∧ a 180=(i.val : ℤ) ∧ a 178=(j.val : ℤ)) (fun a => Rational.Pair a (l.word i j) (f i j))) :
    Paid (row.code (col.code body)) (region p m d) P (fun a => P a ∧ ∀ i j, Rational.Pair a (l.word i j) (f i j))
      (5+(5+(cost+6)*d+6)*m) := by
  let D := region p m d
  let ctrFee := 5+(cost+6)*d
  have rs : SlideCount.scratch row⊆D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have cs : SlideCount.scratch col⊆D :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have go := SlideCount.paid row m ctrFee D (col.code body) (fun _ => P)
    rs (fun _ a h => (dim a h).1) (fun _ {_ _} fr h => keep (fr.mono rs) h) (by
      intro i
      let I (v : Memory) := P v ∧ v 180=(i.val : ℤ)
      have inner := SlideCount.paid col d (cost) D body (fun _ => I)
        cs (fun _ a h => (dim a h.1).2) (fun _ {_ _} fr h => ⟨keep (fr.mono cs) h.1,(fr 180 (by decide)).trans h.2⟩) (by
          intro j
          let a := l.word i j
          have ix := l.hi i j
          have above := l.above
          have lo := l.lo i j
          change a+1<p+2*(m*d) at ix
          change p ≤ a at lo
          have sub : SlidePlane.writes a⊆D := by
            intro n hn
            simp only [SlidePlane.writes,Finset.mem_insert] at hn
            rcases hn with rfl|rfl|rfl|h
            · exact Finset.mem_union_right _ (by simp [SlidePlane.table,a] at *; omega)
            · exact Finset.mem_union_right _ (by simp [SlidePlane.table,a] at *; omega)
            · exact rs (by simp [SlideCount.scratch])
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          have cellPath := (each i j).weaken
            (P' := fun v => I v ∧ SlideCount.head col d j.val v)
            (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩) (fun _ => id)
          apply SlideStraightCost.paid (SlideCount.retain cellPath sub ?_) price
          intro u v h fr _
          have high : 257<a := by omega
          refine ⟨⟨keep (fr.mono sub) h.1.1,?_⟩,?_⟩
          · exact (fr 180 (by simp [SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega)).trans h.1.2
          · exact (fr 178 (by simp [SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega)).trans h.2.1)
      exact inner.widen (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => h) le_rfl)
  exact SlideMemory.paidResult go (paint l f P body keep dim each)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlane
