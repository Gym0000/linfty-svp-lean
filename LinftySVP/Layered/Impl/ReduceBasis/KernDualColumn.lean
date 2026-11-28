import LinftySVP.Layered.Impl.ReduceBasis.KernDualInterface

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern SlideDual

variable {p m d T W X : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => Gram.layout p m d hp bg

private theorem zeroB (E : Env T X L h) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (free : Gram.Free Gram.rows h) (mT : m ≤ T) :
    BRow T X L h zeroVector a.grid {a with residual := fun _ => some 0}.grid (loopSteps m 10) := by
  let state (k : ℕ) := {a with residual := Gram.partialVec a.residual (fun _ => 0) k}
  have loop := counterB Gram.rows L h (fun k => (state k).grid) m (literal 0 (Gram.elem Gram.resCol 20))
    10 s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,zeroVector] using loop : _ → _)
  intro r
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  have f := literalB (a := (state r.val).grid) (E.counter Gram.rows mT r.isLt.le)
    (st.resAt (Gram.row_index h m r)) 0 (by simp [FasterSVP.RAM.bits])
  simpa [Gram.updateRes,state,Gram.partial_step] using f

private theorem diagB (E : Env T X L h) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (i j : Fin d) (dT : d ≤ T) (ci : h 16=some (i.val : ℤ)) (cj : h 18=some (j.val : ℤ)) :
    BRow T X L h diag a.grid {a with product := some (if i=j then 1 else 0)}.grid 18 := by
  have wi := bits_le (z := (i.val : ℤ)) (by positivity) (by omega) E.hX
  have wj := bits_le (z := (j.val : ℤ)) (by positivity) (by omega) E.hX
  have diff (x y : Fin d) := bits_neg_le (z := (x.val : ℤ)-y.val) (abs_le.mpr ⟨by omega,by omega⟩) E.hX
  have z := literalB (a := a.grid) E s.productAt 0 (by simp [FasterSVP.RAM.bits])
  have one := literalB (a := a.grid) E s.productAt 1 (bits_le (by decide) (by have := E.hT; omega) E.hX)
  apply testLessB (S := 14) L h a.grid 16 18 _ _ ci cj E.hT wi wj (diff j i)
  · intro lt
    have ne : i≠j := by rintro rfl; omega
    simpa [Gram.updateProduct,ne] using z.mono (show 10≤14 by decide)
  · intro ge
    apply testLessB (S := 10) L h a.grid 18 16 _ _ cj ci E.hT wj wi (diff i j)
    · intro lt
      have ne : i≠j := by rintro rfl; omega
      simpa [Gram.updateProduct,ne] using z
    · intro le
      have eq : i=j := Fin.ext (by omega)
      simpa [Gram.updateProduct,eq] using one

def correctSteps (m W : ℕ) := dotSteps m W+(18+(binSteps W+(binSteps W+axpySteps m W)))
def columnSteps (m d W : ℕ) := loopSteps m 10+loopSteps d (correctSteps m W)

private theorem correctB (E : Env T X L h) (s : Gram.Static p m d h) (B : Mat m d) (i j : Fin d)
    (D : DualWidths B W X) (mT : m ≤ T) (dT : d ≤ T) (lim : Gram.limit p m d ≤ T)
    (ci : h 16=some (i.val : ℤ)) (cj : h 18=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) :
    BRow T X L h correct (workVec B (dualPrefix B i j.val)).grid
      (workVec B (dualPrefix B i (j.val+1))).grid (correctSteps m W) := by
  let v := dualPrefix B i j.val
  let a := workVec B v
  let x := v ⬝ᵥ col B j
  let z : ℚ := if i=j then 1 else 0
  let t := (x-z)/gsSq B j
  let a₁ := {a with ratio := some x}
  let a₂ := {a₁ with product := some z}
  let a₃ := {a₂ with ratio := some (x-z)}
  let a₄ := {a with ratio := some t}
  have bounds := D.correction i j
  have wd := D.arithmetic
  have G := D.gram
  have zw : Rational.Width z W := by
    dsimp only [z]; split <;> constructor <;> first | exact wd.one | exact Nat.zero_le _
  have room := gramRoom (T := T) (p := p) (m := m) j.val j.isLt lim
  have resRoom : Gram.baseV p m d+m*2+2 ≤ T := by unfold Gram.limit Gram.baseT Gram.baseQ at lim; omega
  have f := dotB (a := a.grid) E 0 s.n s.resView (s.basisView cj) s.ratioAt v (col B j)
    (fun _ => rfl) (fun _ => rfl) bounds.current (fun r => G.basis r j) resRoom room.1 wd.dot (width_mono bounds.dot wd.le)
  have dotp : BRow T X L h delta a.grid a₁.grid (dotSteps m W) := by simpa only [delta,a₁,x,Gram.updateRatio] using f
  have diagp := diagB E s a₁ i j dT ci cj
  have sub := binaryB (a := a₂.grid) E .sub s.ratioAt s.productAt s.ratioAt
    (show a₂.ratio=some x from rfl) (show a₂.product=some z from rfl) bounds.dot zw (width_mono bounds.difference wd.le) wd.bin
  have subp : BRow T X L h subtract a₂.grid a₃.grid (binSteps W) := by
    simpa only [subtract,a₃,Gram.updateRatio,Rational.Kind.value,binSteps] using sub
  have sq : a₃.square j=some (gsSq B j) := by simp [a₃,a₂,a₁,a,workVec,Gram.stage]
  have div := binaryB (a := a₃.grid) E .div s.ratioAt (s.sqAt cj) s.ratioAt
    (show a₃.ratio=some (x-z) from rfl) sq bounds.difference (G.sq j) (width_mono bounds.quotient wd.le) wd.bin
  have divp : BRow T X L h divide a₃.grid a₄.grid (binSteps W) := by
    apply div.weaken
    rw [Gram.updateRatio]
    apply Gram.grid_le
    intro k q hit
    cases k <;> first | exact hit | simp [a₄,a,workVec,Gram.stage,Gram.Data.grid] at hit
  have ax := axpyB E wd s a₄ .star j 18 (by decide) cj free mT v (rationalGS B j) t (fun _ => rfl)
    (by intro r; simp [a₄,a,workVec,Gram.stage,Gram.Data.grid,Gram.Source.key]) rfl rfl
    bounds.quotient (G.gs j) bounds.current bounds.correction
    (fun r => by rw [←prefix_step]; exact width_mono (bounds.next r) wd.le)
  apply (dotp.seq (diagp.seq (subp.seq (divp.seq ax)))).weaken
  apply Gram.grid_le
  intro k q hit
  cases k with
  | residual r => simpa only [Gram.Data.grid,workVec,prefix_step,v,t,x,z] using hit
  | ratio => contradiction
  | _ => exact hit

theorem columnB (E : Env T X L h) (s : Gram.Static p m d h) (B : Mat m d) (i : Fin d)
    (D : DualWidths B W X) (mT : m ≤ T) (dT : d ≤ T) (lim : Gram.limit p m d ≤ T)
    (ci : h 16=some (i.val : ℤ)) (fc : Gram.Free allCols h) (fr : Gram.Free Gram.rows h) :
    BRow T X L h column (Gram.stage B d).grid (workVec B (col (dual B) i)).grid (columnSteps m d W) := by
  have start := zeroB E s (Gram.stage B d) fr mT
  have loop := counterB allCols L h (fun k => (workVec B (dualPrefix B i k)).grid) d correct (correctSteps m W)
    s.rank fc.1 fc.2 E.hT dT E.hX
  have go := loop fun j => correctB (E.counter allCols dT j.isLt.le)
    (s.counter allCols (by decide) (by decide) d j.val) B i j D mT dT lim
    (by simp [allCols,Counter.env,ci]) (by simp [allCols,Counter.env])
    (by simpa [allCols,Gram.Free,Gram.rows,Counter.env] using fr)
  rw [prefix_full,prefix_zero] at go
  exact start.seq go

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
