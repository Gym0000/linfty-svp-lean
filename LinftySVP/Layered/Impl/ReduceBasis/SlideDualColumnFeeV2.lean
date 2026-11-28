import LinftySVP.Layered.Impl.ReduceBasis.SlideDualOperandsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayCost
import LinftySVP.Layered.Impl.ReduceBasis.SlideDotCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing FasterSVP.GDD26
variable {p m d : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => Gram.layout p m d hp bg

def correctionFee (m W : ℕ) := dotFee m W+(18+(Kern.binSteps W+(Kern.binSteps W+Kern.axpySteps m W)))
def columnFee (m d W : ℕ) := (5+(10+6)*m)+(5+(correctionFee m W+6)*d)

private theorem zeroPaid (s : Gram.Static p m d h) (a : Gram.Data m d) (free : Gram.Free Gram.rows h) :
    Within zeroVector ((L).store h a.grid) ((L).store h {a with residual := fun _ => some 0}.grid) (5+(10+6)*m) := by
  let state (k : ℕ) := {a with residual := Gram.partialVec a.residual (fun _ => 0) k}
  have loop := SlideArrayCost.counter Gram.rows L h (fun k => (state k).grid) m 10 (literal 0 (Gram.elem Gram.resCol 20))
    s.n free.1 free.2
  apply (by simpa [state,zeroVector] using loop : _ → _)
  intro r
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  let f := literalPath (l := L) (a := (state r.val).grid) (st.resAt (Gram.row_index h m r)) 0
  simpa [Gram.updateRes,state,Gram.partial_step] using Within.ofStraight ⟨f⟩ (show SlideStraightCost.price (literal 0 (Gram.elem Gram.resCol 20))=some 10 from rfl)

private theorem correctPaid {T X : ℕ} (s : Gram.Static p m d h) (B : Mat m d) (full : FullColRank B) (i j : Fin d)
    (E : Kern.Env T X L h) (wd : Kern.Widths m (SlideSizeBounds.dataWidth B) X) (mT : m ≤ T)
    (colI : h 16=some (i.val : ℤ)) (colJ : h 18=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) :
    Within correct ((L).store h (workVec B (dualPrefix B i j.val)).grid) ((L).store h (workVec B (dualPrefix B i (j.val+1))).grid)
      (correctionFee m (SlideSizeBounds.dataWidth B)) := by
  let v := dualPrefix B i j.val
  let a := workVec B v
  let x := v ⬝ᵥ col B j
  let z : ℚ := if i=j then 1 else 0
  let t := (x-z)/gsSq B j
  let a₁ := {a with ratio := some x}
  let a₂ := {a₁ with product := some z}
  let a₃ := {a₂ with ratio := some (x-z)}
  let a₄ := {a with ratio := some t}
  let W := SlideSizeBounds.dataWidth B
  have bounds := operands B full i j
  have G := (SlideSizeBounds.sizeOperands B full 0).gram
  have zw : Rational.Width z W := by
    have one : 1 ≤ W := wd.one
    dsimp only [z]; split <;> constructor <;> first | exact one | exact Nat.zero_le _
  let f := dotBound (l := L) (a := a.grid) 0 s.n s.resView (s.basisView colJ) s.ratioAt
    v (col B j) (fun _ => rfl) (fun _ => rfl) W bounds.current (fun r => G.basis r j)
  have dotp : Within delta ((L).store h a.grid) ((L).store h a₁.grid) (dotFee m W) := by simpa only [delta,a₁,x,Gram.updateRatio] using f
  obtain ⟨diagp⟩ := diagPath (hp := hp) (bg := bg) s a₁ i j colI colJ
  have diagPaid := Within.ofStraight ⟨diagp⟩ (show SlideStraightCost.price diag=some 18 from rfl)
  obtain ⟨sub,subBound⟩ := Kern.binaryB (l := L) (a := a₂.grid) E .sub s.ratioAt s.productAt s.ratioAt
    (show a₂.ratio=some x from rfl) (show a₂.product=some z from rfl) bounds.dot zw (Kern.width_mono bounds.difference wd.le) wd.bin
  have subp : Within subtract ((L).store h a₂.grid) ((L).store h a₃.grid) (Kern.binSteps W) := by
    have cost : Within _ _ _ (Kern.binSteps W) := ⟨sub,subBound.steps⟩
    simpa only [subtract,a₃,Gram.updateRatio,Rational.Kind.value] using cost
  have sq : a₃.square j=some (gsSq B j) := by simp [a₃,a₂,a₁,a,workVec,Gram.stage,j.isLt]
  obtain ⟨dividePath,divideBound⟩ := Kern.binaryB (l := L) (a := a₃.grid) E .div s.ratioAt (s.sqAt colJ) s.ratioAt
    (show a₃.ratio=some (x-z) from rfl) sq bounds.difference (G.sq j) (Kern.width_mono bounds.quotient wd.le) wd.bin
  have divp : Within divide ((L).store h a₃.grid) ((L).store h a₄.grid) (Kern.binSteps W) := by
    refine ⟨dividePath.weaken ?_,divideBound.steps⟩
    rw [Gram.updateRatio]
    apply Gram.grid_le
    intro k q hit
    cases k <;> first | exact hit | simp [a₄,a,workVec,Gram.stage,Gram.Data.grid] at hit
  obtain ⟨ax,axCost⟩ := Kern.axpyB E wd s a₄ .star j 18 (by decide) colJ free mT v
    (rationalGS B j) t (fun _ => rfl)
    (by intro r; simp [a₄,a,workVec,Gram.stage,Gram.Data.grid,Gram.Source.key,j.isLt]) rfl rfl bounds.quotient (G.gs j) bounds.current bounds.correction
    (fun r => by rw [←prefix_step]; exact Kern.width_mono (bounds.next r) wd.le)
  have last : Within _ _ _ (Kern.axpySteps m W) := ⟨ax,axCost.steps⟩
  apply (dotp.seq (diagPaid.seq (subp.seq (divp.seq last)))).weaken
  apply Gram.grid_le
  intro k q hit
  cases k with
  | residual r => simpa only [Gram.Data.grid,workVec,prefix_step,v,t,x,z] using hit
  | ratio => contradiction
  | _ => exact hit

theorem columnPaid {T X} (s : Gram.Static p m d h) (B : Mat m d) (full : FullColRank B) (i : Fin d)
    (E : Kern.Env T X L h) (wd : Kern.Widths m (SlideSizeBounds.dataWidth B) X) (mT : m ≤ T) (dT : d ≤ T)
    (colI : h 16=some (i.val : ℤ)) (fc : Gram.Free allCols h) (fr : Gram.Free Gram.rows h) :
    Within column ((L).store h (Gram.stage B d).grid) ((L).store h (workVec B (col (dual B) i)).grid) (columnFee m d (SlideSizeBounds.dataWidth B)) := by
  have zero := zeroPaid (hp := hp) (bg := bg) s (Gram.stage B d) fr
  have loop := SlideArrayCost.counter allCols L h (fun k => (workVec B (dualPrefix B i k )).grid) d (correctionFee m (SlideSizeBounds.dataWidth B)) correct s.rank fc.1 fc.2
  have go := loop fun j => correctPaid (hp := hp) (bg := bg)
    (s.counter allCols (by decide) (by decide) d j.val) B full i j (E.counter allCols dT j.isLt.le) wd mT
    (by simp [allCols,Counter.env,colI]) (by simp [allCols,Counter.env])
    (by simpa [allCols,Gram.Free,Gram.rows,Counter.env] using fr)
  rw [prefix_full,prefix_zero] at go
  exact zero.seq go

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
