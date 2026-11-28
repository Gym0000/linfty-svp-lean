import LinftySVP.Layered.Impl.ReduceBasis.Kern3Widths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26

open private LLL.bounds from LinftySVP.Layered.Impl.ReduceBasis.LLLContract

theorem limit_le {p m d T : ℕ} (h : addressTop p m d ≤ T) : LLL.limit p m d ≤ T :=
  (le_max_left ..).trans h

theorem gramLimit_le {p m d T : ℕ} (h : addressTop p m d ≤ T) : Gram.limit p m d ≤ T := by
  have b := limit_le h
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at b
  omega

theorem headOK {p m d T : ℕ} (hp : 257 < p) (room : addressTop p m d ≤ T) : HeadOK T (LLL.headers p m d) := by
  by_cases hd : 0 < d
  · exact lllHeadOK hd (limit_le room)
  obtain rfl : d=0 := by omega
  have cap : LLL.cacheBase p m 0 + 5 ≤ T := (le_max_right ..).trans room
  unfold LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at cap
  intro q z hz
  unfold LLL.headers SizePass.headers Gram.headers at hz
  split at hz <;> (try split at hz) <;> (try split at hz) <;> simp only [Option.some.injEq,reduceCtorEq] at hz <;>
    subst hz <;> refine ⟨_,rfl,?_⟩ <;>
    simp [LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] at * <;> omega

theorem trimmedHead {p m d T : ℕ} (hp : 257 < p) (room : addressTop p m d ≤ T) {h : Headers}
    (sh : LLL.Shape p m d h) : HeadOK T (trim h) := by
  intro q z hz
  unfold trim at hz
  split at hz
  · rename_i sq
    rw [sh q sq] at hz
    exact headOK hp room q z hz
  · contradiction

theorem arenaBounds {p m d T : ℕ} (hp : 257 < p) (room : addressTop p m d ≤ T) (bg : Store) :
    ∀ k, (LLL.layout p m d hp bg).addr k+2 ≤ T := by
  intro k
  have b := (LLL.bounds hp bg k).2
  have cap := limit_le room
  omega

theorem gramEnv {p m d T X : ℕ} (hp : 257 < p) (room : addressTop p m d ≤ T) (hx : T.size ≤ X)
    {h : Headers} (head : HeadOK T h) (bg : Store) : Env T X (Gram.layout p m d hp bg) h := by
  have E := SlideVolume.gramEnv (q := 0) hp bg (gramLimit_le room) (Nat.zero_le _) hx
  exact ⟨head,E.lay,E.hT,E.hX⟩

theorem basisMeterAny {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (emp : h 41=none ∧ h 42=none) (room : addressTop p m d ≤ T) (hx : T.size ≤ X) (two : 2 ≤ X)
    (mT : m ≤ T) (wB : ∀ i j, Rational.Width (a.gram.basis i j) X) (w : (C5.width a.gram.basis).size ≤ X) :
    TPath T X LLL.basisWidth ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store (Function.update h 50 (some (C5.width a.gram.basis : ℤ))) a.grid) := by
  by_cases hd : 0<d
  · exact basisMeterT hp bg sh a fr fc emp hd (limit_le room) hx two mT wB w
  obtain rfl : d=0 := by omega
  apply widthE _ h a.grid Gram.rows _ a.gram.basis (fun _ _ j => j.elim0)
    (by simp [LLL.EntrySafe,Gram.elem,Gram.basisCol]) rfl rfl (by decide) sh.static.n sh.static.rank fr fc emp
    (arenaBounds hp room bg) (limit_bounds hp (limit_le room)).1 hx two mT (Nat.zero_le _)
    (fun _ _ j => j.elim0) wB w

theorem changeMeterZero {T X p m : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m 0 h)
    (a : LLL.StateData m 0) (V : Change 0) (fr : Gram.Free SizePass.rankRows h) (fc : Gram.Free Gram.cols h)
    (emp : h 41=none ∧ h 42=none) (room : addressTop p m 0 ≤ T) (hx : T.size ≤ X) (two : 2 ≤ X)
    (w : (C5.width (intMatrixRat V)).size ≤ X) :
    TPath T X LLL.changeWidth ((LLL.layout p m 0 hp bg).store h a.grid)
      ((LLL.layout p m 0 hp bg).store (Function.update h 50 (some (C5.width (intMatrixRat V) : ℤ))) a.grid) := by
  apply widthE _ h a.grid SizePass.rankRows _ (intMatrixRat V) (fun _ _ j => j.elim0)
    (by simp [LLL.EntrySafe,Gram.elem,LLL.uCol]) rfl rfl (by decide) sh.static.rank sh.static.rank fr fc emp
    (arenaBounds hp room bg) (limit_bounds hp (limit_le room)).1 hx two (Nat.zero_le _) (Nat.zero_le _)
    (fun _ _ j => j.elim0) (fun _ j => j.elim0) w

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
