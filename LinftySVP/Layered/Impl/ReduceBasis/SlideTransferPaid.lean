import LinftySVP.Layered.Impl.ReduceBasis.SlideTransfer
import LinftySVP.Layered.Impl.ReduceBasis.SlideCount
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideMatrices (row col)
open private cell from LinftySVP.Layered.Impl.ReduceBasis.SlideTransfer

def cellFee (compact : Bool) := if compact then 13 else 15
def tableFee (compact : Bool) (m d : ℕ) := 5+(5+(cellFee compact+6)*d+6)*m

theorem cell_price (compact : Bool) :
    SlideStraightCost.price (SlideMatrices.transferCell compact)=some (cellFee compact) := by
  cases compact <;> rfl

/-- The two counters run at the physical dimensions, including either empty dimension.
The charge covers the final guard and both counter initializations. -/
theorem paid {m d} (A : Mat m d) (compact : Bool) (src dst : ℕ) (above : 257<dst) :
    Paid (SlideMatrices.transferCode compact) (SlidePlane.region dst m d) (Input A compact src dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear j i) (A i j)) (tableFee compact m d) := by
  let D := SlidePlane.region dst m d
  let P := Input A compact src dst
  let ctrFee := 5+(cellFee compact+6)*d
  have rs : SlideCount.scratch row⊆D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have cs : SlideCount.scratch col⊆D :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have go := SlideCount.paid row m ctrFee D (col.code (SlideMatrices.transferCell compact)) (fun _ => P)
    rs (fun _ _ h => h.rows) (fun _ {_ _} fr h => h.keep (fr.mono rs)) (by
      intro i
      let I (v : Memory) := P v ∧ v 180=(i.val : ℤ)
      have inner := SlideCount.paid col d (cellFee compact) D (SlideMatrices.transferCell compact) (fun _ => I)
        cs (fun _ _ h => h.1.rank) (fun _ {_ _} fr h => ⟨h.1.keep (fr.mono cs),(fr 180 (by decide)).trans h.2⟩) (by
          intro j
          let a := dst+2*linear j i
          have ix := (colMap dst m d above).hi i j
          change a+1<dst+2*(m*d) at ix
          have sub : SlidePlane.writes a⊆D := by
            intro n hn
            simp only [SlidePlane.writes,Finset.mem_insert] at hn
            rcases hn with rfl|rfl|rfl|h
            · exact Finset.mem_union_right _ (by simp [SlidePlane.table,a] at *; omega)
            · exact Finset.mem_union_right _ (by simp [SlidePlane.table,a] at *; omega)
            · exact rs (by simp [SlideCount.scratch])
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          have cellPath := (cell A compact src dst i j).weaken
            (P' := fun v => I v ∧ SlideCount.head col d j.val v)
            (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩) (fun _ => id)
          apply SlideStraightCost.paid (SlideCount.retain cellPath sub ?_) (cell_price compact)
          intro u v h fr _
          refine ⟨⟨h.1.1.keep (fr.mono sub),?_⟩,?_⟩
          · exact (fr 180 (by simp [SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega)).trans h.1.2
          · exact (fr 178 (by simp [SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega)).trans h.2.1)
      exact inner.widen (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => h) le_rfl)
  exact go.result (run A compact src dst above)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
