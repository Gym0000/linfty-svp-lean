import LinftySVP.Layered.Impl.ReduceBasis.SlideApplyFrameCharge
import LinftySVP.Layered.Impl.ReduceBasis.SlideCombineCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProduct
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost
open SlideWire (word changeGrid)
open FasterSVP.GDD26 (intMatrixRat)

def productFee (d W : ℕ) := 5+(5+(dotFee d W+6)*d+6)*d

theorem pricedPath {d p} (U R : Change d) (hp : 257<p) :
    let l := LLL.layout p d d hp (fun _ => none)
    let h := LLL.headers p d d
    Within LLL.multiply (l.store h (inputs U R)) (l.store h (output U R)) (productFee d (width (intMatrixRat U)+width (intMatrixRat R))) := by
  intro l h
  let e := l
  let plane := LLL.vPlane d d
  let f := fun i j => (combine U R i j : ℚ)
  let st := (LLL.Shape.initial p d d).static
  apply tabulate plane e h Gram.cols SizePass.rankRows (inputs U R) f LLL.multiplyEntry _ st.rank ⟨rfl,rfl⟩
  · intro j; exact ⟨rfl,rfl,rfl⟩
  intro j i g
  let sh := (st.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  let hh := SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val
  have ri : hh 20=some (i.val : ℤ) := rfl
  have cj : hh 16=some (j.val : ℤ) := rfl
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  let call := dotBound (l := e) (a := g) 1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj)
    (fun k => (U i k : ℚ)) (fun k => (R k j : ℚ)) left right (width (intMatrixRat U)+width (intMatrixRat R))
    (fun k => widthAt (intMatrixRat U) i k (Nat.le_add_right ..)) (fun k => widthAt (intMatrixRat R) k j (Nat.le_add_left ..))
  have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  exact val ▸ call

theorem densePaid {p d} (U R : Change d) (hp : 257<p) :
    Paid LLL.multiply (LLL.owned p d d)
      (fun u => SlideDescriptors.Described p d d u ∧
        SlideInstall.Data (word (changeGrid U)) (LLL.uBase p d d) u ∧
        SlideInstall.Data (word (intMatrixRat R)) (SizePass.baseU p d d) u)
      (SlideInstall.Data (word (changeGrid (combine U R))) (LLL.vBase p d d)) (productFee d (width (intMatrixRat U)+width (intMatrixRat R))) := by
  exact (pricedPath U R hp).paid (dense U R hp) (denseSource U R hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProduct
