import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLIter

/-! `LLL.multiply` (the transform product `combine U R` into the next-change
plane, `d²` dot products of length `d`) on a real LLL header state. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

theorem multiplyT {T X W p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (U R : Change d)
    (uData : ∀ i j, a.u i j=some (U i j : ℚ)) (rData : ∀ i j, a.tables.change j i=some (R i j : ℚ))
    (fc : Gram.Free Gram.cols h) (fr : Gram.Free SizePass.rankRows h) (hd : 0<d) (lim : LLL.limit p m d ≤ T)
    (hX : T.size ≤ X) (uw : ∀ i j, Rational.Width (U i j : ℚ) W) (rw' : ∀ i j, Rational.Width (R i j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ X) (wr : ∀ i j, Rational.Width (combine U R i j : ℚ) X) :
    TPath T X LLL.multiply ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store h {a with v := fun i j => some (combine U R i j : ℚ)}.grid) := by
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  have unf := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  have s := (trimShape sh).static
  have E := trimEnv hp bg hd lim hX sh
  have fc' := trimFree fc
  let plane := LLL.vPlane m d
  let f (i j : Fin d) := (combine U R i j : ℚ)
  have go : BRow T X (LLL.layout p m d hp bg) (trim h) LLL.multiply a.grid
      {a with v := fun i j => some (combine U R i j : ℚ)}.grid (loopSteps d (loopSteps d (dotSteps d W))) := by
    rw [← LLL.paintV a f]
    apply tabulateB plane _ (trim h) Gram.cols SizePass.rankRows a.grid f LLL.multiplyEntry s.rank fc' ?_ hT
      (by omega) (by omega) hX
    · intro j i g
      let sh2 := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
        SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
      have E' := (E.counter Gram.cols (by omega) j.isLt.le).counter SizePass.rankRows (by omega) i.isLt.le
      have ri : SizePass.rankRows.env (Gram.cols.env (trim h) d j.val) d i.val 20=some (i.val : ℤ) := by
        simp [SizePass.rankRows,Counter.env]
      have cj : SizePass.rankRows.env (Gram.cols.env (trim h) d j.val) d i.val 16=some (j.val : ℤ) := by
        simp [SizePass.rankRows,Gram.cols,Counter.env]
      have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
        rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
        exact uData i k
      have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
        rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
        exact rData k j
      have il := i.isLt; have jl := j.isLt
      have tv : LLL.uBase p m d+2*i.val+d*(2*d)+2 ≤ T := by
        unfold LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT
          Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
        have e : d*(2*d)=2*(d*d) := by ring
        omega
      have tu : SizePass.baseU p m d+2*j.val+d*(2*d)+2 ≤ T := by
        unfold SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
        have e : d*(2*d)=2*(d*d) := by ring
        omega
      have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
        simp [f,combine,Matrix.mul_apply,dotProduct]
      have call := dotB (a := g) (W := W) E' 1 sh2.rank (sh2.uView ri) (sh2.rView cj) (sh2.vAt ri cj)
        (fun k => (U i k : ℚ)) (fun k => (R k j : ℚ)) left right (fun k => uw i k) (fun k => rw' k j) tv tu hD
        (val ▸ wr i j)
      exact val ▸ call
    · intro j
      obtain ⟨r₁,r₂⟩ := trimFree fr
      simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨r₁,r₂⟩
  exact ⟨_,recoverB (LLL.transformPath (hp := hp) (bg := bg) sh.static a U R uData rData fc fr) go (trim_inc _ _ h)⟩

/-- `LLL.iteration` with only the bad-pair choice `LLLCache.code` left as an
obligation: size reduction, transform product and both plane copies are
discharged. `W'` bounds the transform factors (cwork's `transformWidth`). -/
theorem iterChooseT {T X W W' p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (A : Mat m d) (U : Change d) (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (frr : Gram.Free SizePass.rankRows h)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T)
    (wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X) (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W') (rw' : ∀ i j, Rational.Width (sizeReductionChange A 0 i j : ℚ) W')
    (hD : 1+d*(2*W'+1) ≤ X)
    (choose : TPath T X LLLCache.code ((LLL.layout p m d hp bg).store h (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp bg).store (Function.update h 29 (some (LLLCache.tagValue (reduceSuffix A 0) : ℤ)))
        (LLL.reducedData A U).grid)) :
    TPath T X LLL.iteration ((LLL.layout p m d hp bg).store h (LLL.initialData A U).grid)
      ((LLL.layout p m d hp bg).store (Function.update h 29 (some (LLLCache.tagValue (reduceSuffix A 0) : ℤ)))
        (LLL.reducedData A U).grid) :=
  iterT hp bg sh A U wd SW fc fp fr frr hd lim hX mT wC wV
    (multiplyT hp bg sh (LLL.sizedData A U) U (sizeReductionChange A 0) (fun _ _ => rfl)
      (by intro i j; simp [LLL.sizedData,SizePass.stage]) fc frr hd lim hX uw rw' hD (fun i j => wV i j)) choose

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
