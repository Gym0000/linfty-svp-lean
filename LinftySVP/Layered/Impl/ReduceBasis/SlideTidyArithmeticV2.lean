import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSizePassV2
import LinftySVP.Layered.Impl.ReduceBasis.KernApply

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing FasterSVP.GDD26
open private LLL.bounds from LinftySVP.Layered.Impl.ReduceBasis.LLLContract
variable {p m d} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg

theorem changeBasisPaid (s : LLL.Static p m d h) (B : Mat m d) (U : Change d)
    (natural : SlideLLL.NaturalHeaders h) (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h) (fresh : h 30=none ∧ h 31=none) :
    Within changeBasis ((L).store h (LLL.initialData B U).grid) ((L).store h (LLL.initialData (applyChange B U) U).grid)
      (Kern.applySteps m d (width B+width (intMatrixRat U))+SlideLLL.tableFee m d 16) := by
  let a := LLL.initialData B U
  let A := applyChange B U
  let b := {a with tables := {a.tables with output := fun j r => some (A r j)}}
  let W := width B+width (intMatrixRat U)
  let T := SlideLLL.headerTop h+LLL.limit p m d+257
  let X := T.size+(1+d*(2*W+1))+width A
  have E : Kern.Env T X L h := by
    refine ⟨SlideLLL.naturalHead natural (by dsimp only [T]; omega),?_,by dsimp only [T]; omega,by dsimp only [X]; omega⟩
    intro k; have here := (LLL.bounds hp bg k).2; dsimp only [T]; omega
  obtain ⟨mu,mb⟩ := Kern.applyCodeB (W := W) E s a U (fun _ _ => rfl) fc fr fresh
    (fun r k => SlideArrayCost.widthAt B r k (Nat.le_add_right ..))
    (fun k j => SlideArrayCost.widthAt (intMatrixRat U) k j (Nat.le_add_left ..))
    (by dsimp only [X]; omega) (fun r j => SlideArrayCost.widthAt A r j (by dsimp only [X]; omega))
    (by dsimp only [T]; omega)
  have mul : Within SlideApply.code ((L).store h a.grid) ((L).store h b.grid) (Kern.applySteps m d W) := ⟨mu,mb.steps⟩
  apply (mul.seq (SlideLLL.copyBasisPaid (hp := hp) (bg := bg) s b A (fun _ _ => rfl) fc fr)).weaken
  apply Gram.grid_le
  exact keepInputs _ _ _ rfl (fun _ _ => rfl)

theorem reduceChangePaid (s : LLL.Static p m d h) (B A : Mat m d) (U : Change d) (full : FullColRank B)
    (eqA : A=applyChange B U) (af : FullColRank A) (natural : SlideLLL.NaturalHeaders h)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    Within reduceChange ((L).store h (LLL.initialData A U).grid) ((L).store h (LLL.initialData A (LLL.updated A U)).grid)
      (Kern.sizeSteps m d (SlideSizeBounds.dataWidth A)+(SlideLLL.tableFee d d (dotFee d (SlideLLL.transformWidth B A))+SlideLLL.tableFee d d 16)) := by
  let a := LLL.sizedData A U
  let V := LLL.updated A U
  let b := {a with v := fun i j => some (V i j : ℚ)}
  have size := SlideLLL.sizePassPaid hp bg s A U af natural fc fp fr
  obtain ⟨wu,wr⟩ := SlideLLL.transformWidths B A U full eqA af
  have mul := SlideLLL.transformPaid (hp := hp) (bg := bg) s a U (sizeReductionChange A 0) (fun _ _ => rfl)
    (by intro i j; simp [a,LLL.sizedData,SizePass.stage]) (SlideLLL.transformWidth B A) wu wr fc fr
  have copy := SlideLLL.copyUPaid (hp := hp) (bg := bg) s b V (fun _ _ => rfl) fc fr
  apply (size.seq (mul.seq copy)).weaken
  apply Gram.grid_le
  exact keepInputs _ _ _ rfl (fun _ _ => rfl)

private theorem measurePaid {K : Type} {t : Text} {p m d w n cost : ℕ} (l : Layout K) (a : Grid K)
    (measured : Within t (l.store (sumHeaders p m d w) a)
      (l.store (Function.update (sumHeaders p m d w) 50 (some (n : ℤ))) a) cost) :
    Within (measure t) (l.store (sumHeaders p m d w) a) (l.store (sumHeaders p m d (w+n)) a) (cost+1) := by
  let g := Function.update (sumHeaders p m d w) (50 : Port) (some (n : ℤ))
  obtain ⟨add⟩ := arithPath l a [.add 60 60 50] g (by simp [defined,Arith.ready,g,sumHeaders])
  have plus := Within.ofStraight ⟨add⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic [.add 60 60 50])=some 1 from rfl)
  apply (measured.seq plus).weaken (headers_inc _ _ ?_)
  intro b z hz
  by_cases b₁ : b=60 <;> by_cases b₂ : b=50
  all_goals simp_all [result,Arith.update,Arith.val,Arith.dst,g,sumHeaders,Function.update_apply,
    LLL.headers,SizePass.headers,Gram.headers]

theorem measureBasisPaid (B : Mat m d) (U : Change d) (w : ℕ) :
    let a := (LLL.initialData B U).grid
    Within (measure LLL.basisWidth) ((L).store (sumHeaders p m d w) a)
      ((L).store (sumHeaders p m d (w+width B)) a) (SlideLLL.widthFee B+1) := by
  intro a
  apply measurePaid
  exact SlideLLL.basisMeterPaid hp bg (sumStatic p m d w) (LLL.initialData B U) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem measureChangePaid (B : Mat m d) (U : Change d) (w : ℕ) :
    let a := (LLL.initialData B U).grid
    Within (measure LLL.changeWidth) ((L).store (sumHeaders p m d w) a)
      ((L).store (sumHeaders p m d (w+width (intMatrixRat U))) a) (SlideLLL.widthFee (intMatrixRat U).transpose+1) := by
  intro a
  apply measurePaid
  exact SlideLLL.changeMeterPaid hp bg (sumStatic p m d w) (LLL.initialData B U) U (fun _ _ => rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
