import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLLoop
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Meter

/-! The two LLL-arena meters `LLL.basisWidth` and `LLL.changeWidth` as
bounded paths on every header state of the LLL shape, and the reduction of
one charged LLL pass (`LLL.chargedIteration`) to its numerical body
`LLL.iteration` and the ledger update `LLL.billCode`. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

theorem shapeEntry {T p m d : ℕ} (hd : 0<d) (lim : LLL.limit p m d ≤ T) {h : Headers} (sh : LLL.Shape p m d h)
    (base : Port) (fb : LLL.Fixed base) (sb : LLL.ShapeSlot base) (g : Headers) (same : LLL.Agrees h g)
    (z : ℤ) (hz : g base=some z) : ∃ n : ℕ, z=n ∧ n ≤ T := by
  rw [same base fb,sh base sb] at hz
  exact lllHeadOK hd lim _ _ hz

/-- `LLL.basisWidth` on any LLL header state. -/
theorem basisMeterT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (empty : h 41=none ∧ h 42=none) (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X)
    (mT : m ≤ T) (wB : ∀ i j, Rational.Width (a.gram.basis i j) X)
    (wtot : bits ((C5.width a.gram.basis : ℕ) : ℤ) ≤ X) :
    TPath T X LLL.basisWidth ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store (Function.update h 50 (some (C5.width a.gram.basis : ℤ))) a.grid) := by
  have s := sh.static
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  have lay := (lllEnv (hp := hp) (bg := bg) (X := X) hd lim hX).lay
  apply widthE _ h a.grid Gram.rows _ a.gram.basis _ (by simp [LLL.EntrySafe,Gram.elem,Gram.basisCol,LLL.uCol]) rfl rfl
    (by decide) s.n s.rank fr fc empty lay hT hX two mT (by omega) _ wB wtot
  · intro g i j same ri cj
    let gs := (s.move same).toStatic
    let loc := ((gs.basisAt (hp := hp) (bg := fun _ => none) ri cj).left (SizePass.extra p m d hp (fun _ => none))
      (SizePass.separated hp _)).left (LLL.auxLayout p m d hp bg) (LLL.separated hp bg)
    exact ⟨_,loc,rfl⟩
  · intro g i j same ri cj q z hq hz
    simp only [Gram.elem,Gram.basisCol] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) g same z hz
    · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) g same z hz
    · rw [ri] at hz; obtain rfl := Option.some.inj hz; exact ⟨i.val,rfl,by omega⟩
    · rw [cj] at hz; obtain rfl := Option.some.inj hz; exact ⟨j.val,rfl,by omega⟩

/-- `LLL.changeWidth` on any LLL header state holding the change `U`. -/
theorem changeMeterT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (U : Change d) (stored : ∀ i j, a.u i j=some (U i j : ℚ))
    (fr : Gram.Free SizePass.rankRows h) (fc : Gram.Free Gram.cols h)
    (empty : h 41=none ∧ h 42=none) (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X)
    (wU : ∀ i j, Rational.Width (U i j : ℚ) X)
    (wtot : bits ((C5.width (intMatrixRat U) : ℕ) : ℤ) ≤ X) :
    TPath T X LLL.changeWidth ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store (Function.update h 50 (some (C5.width (intMatrixRat U) : ℤ))) a.grid) := by
  have s := sh.static
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  have lay := (lllEnv (hp := hp) (bg := bg) (X := X) hd lim hX).lay
  rw [← LLL.transpose_width (intMatrixRat U)] at wtot ⊢
  apply widthE _ h a.grid SizePass.rankRows _ (intMatrixRat U).transpose _
    (by simp [LLL.EntrySafe,Gram.elem,Gram.basisCol,LLL.uCol]) rfl rfl (by decide) s.rank s.rank fr fc empty lay hT hX
    two (by omega) (by omega) _ (fun i j => by simpa [intMatrixRat] using wU j i) wtot
  · intro g i j same ri cj
    exact ⟨_,(s.move same).uAt (hp := hp) (bg := bg) cj ri,stored j i⟩
  · intro g i j same ri cj q z hq hz
    simp only [Gram.elem,LLL.uCol] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) g same z hz
    · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) g same z hz
    · rw [ri] at hz; obtain rfl := Option.some.inj hz; exact ⟨i.val,rfl,by omega⟩
    · rw [cj] at hz; obtain rfl := Option.some.inj hz; exact ⟨j.val,rfl,by omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
