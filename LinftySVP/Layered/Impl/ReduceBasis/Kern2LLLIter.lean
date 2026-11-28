import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLLoop

/-! Numerical pieces of one LLL pass on the actual header states, which carry
large arithmetic words (fuel, ledger, widths). Each piece is bounded on the
header state trimmed to the LLL shape slots (descriptors only, all below the
arena limit) with the ckern library, and transferred to the real state by
same-run recovery from the original path (`Kern2.recoverB`). -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern
open private LLL.afterCopy from LinftySVP.Layered.Impl.ReduceBasis.LLLIteration

open Classical in
/-- The header state restricted to the LLL shape slots. -/
noncomputable def trim (h : Headers) : Headers := fun q => if LLL.ShapeSlot q then h q else none

theorem trim_inc {K} (l : Layout K) (a : Grid K) (h : Headers) : Included (l.store (trim h) a) (l.store h a) :=
  headers_inc l a (fun q z hz => by unfold trim at hz; split at hz <;> simp_all)

theorem trim_of_none {h : Headers} {q : Port} (hq : h q=none) : trim h q=none := by
  unfold trim; split <;> simp_all

theorem trimFree {h : Headers} {c : Counter} (f : Gram.Free c h) : Gram.Free c (trim h) :=
  ⟨trim_of_none f.1,trim_of_none f.2⟩

theorem trimShape {p m d : ℕ} {h : Headers} (sh : LLL.Shape p m d h) : LLL.Shape p m d (trim h) := by
  intro b hb; unfold trim; rw [if_pos hb]; exact sh b hb

theorem trimHead {T p m d : ℕ} (hd : 0<d) (lim : LLL.limit p m d ≤ T) {h : Headers} (sh : LLL.Shape p m d h) :
    HeadOK T (trim h) := by
  intro q z hz
  unfold trim at hz
  split at hz
  · rename_i hq; rw [sh q hq] at hz; exact lllHeadOK hd lim q z hz
  · simp at hz

theorem trimEnv {T X p m d : ℕ} (hp : 257<p) (bg : Store) (hd : 0<d) (lim : LLL.limit p m d ≤ T)
    (hX : T.size ≤ X) {h : Headers} (sh : LLL.Shape p m d h) : Env T X (LLL.layout p m d hp bg) (trim h) :=
  let E := lllEnv (hp := hp) (bg := bg) hd lim hX
  ⟨trimHead hd lim sh,E.lay,E.hT,E.hX⟩

/-- `SizePass.code` inside the LLL arena, all header words bounded by `T`. -/
theorem sizePassT {T X W p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (st : LLL.Static p m d h)
    (A : Mat m d) (U : Change d) (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (prior : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (head : HeadOK T h) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T) (dT : d ≤ T) :
    BPath T X SizePass.code ((LLL.layout p m d hp bg).store h (LLL.initialData A U).grid)
      ((LLL.layout p m d hp bg).store h (LLL.sizedData A U).grid) (sizeSteps m d W) := by
  have u := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase at u
  have slim : SizePass.limit p m d ≤ T := by omega
  have bound : Gram.limit p m d ≤ T := by
    have v := slim
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at v
    omega
  have env (rest : Store) : Env T X (SizePass.layout p m d hp rest) h := by
    have base := Kern.sizeEnv (m := m) (d := d) (cut := 0) hp rest (T := T) (X := X) slim (Nat.zero_le _) hX
    exact ⟨head,base.lay,base.hT,base.hX⟩
  apply liftLeftB (SizePass.layout p m d hp (fun _ => none)) (LLL.auxLayout p m d hp bg) (LLL.separated hp bg)
    (LLL.initialData A U).aux
  intro rest
  let E := env rest
  have gram := liftB rest (SizePass.stage A 0 0) (S := Kern.gramSteps m d W) (by
    intro extra
    change BRow T X _ h Gram.code (Gram.Data.start A).grid (Gram.stage A d).grid (Kern.gramSteps m d W)
    rw [show Gram.Data.start A=Gram.stage A 0 by simp [Gram.Data.start,Gram.stage]]
    exact tableB (E.gram extra) wd st.toStatic A fc prior fr SW.gram bound mT dT)
  exact gram.seq (fromCacheB E wd st.toSize A fc prior.1 fr SW bound mT dT (Nat.zero_le _))

/-- `SizePass.code` on a real LLL header state (any extra arithmetic words). -/
theorem sizePassTrimT {T X W p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (A : Mat m d) (U : Change d) (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (prior : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T) :
    TPath T X SizePass.code ((LLL.layout p m d hp bg).store h (LLL.initialData A U).grid)
      ((LLL.layout p m d hp bg).store h (LLL.sizedData A U).grid) := by
  obtain ⟨_,dT⟩ := limit_bounds hp lim
  have f := sizePassT hp bg (trimShape sh).static A U wd SW (trimFree fc) (trimFree prior) (trimFree fr)
    (trimHead hd lim sh) lim hX mT (by omega)
  exact ⟨_,recoverB (LLL.reduce hp bg sh.static A U fc prior fr) f (trim_inc _ _ h)⟩

/-- `LLL.copyBasis` (size-reduced output table back into the basis plane). -/
theorem copyBasisT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (C : Mat m d) (data : ∀ i j, a.tables.output j i=some (C i j))
    (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h) (hd : 0<d) (lim : LLL.limit p m d ≤ T)
    (hX : T.size ≤ X) (mT : m ≤ T) (wC : ∀ i j, Rational.Width (C i j) X) :
    TPath T X LLL.copyBasis ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store h {a with gram := {a.gram with basis := C}}.grid) := by
  obtain ⟨_,dT⟩ := limit_bounds hp lim
  have s := (trimShape sh).static
  have E := trimEnv hp bg hd lim hX sh
  have fc' := trimFree fc
  have fr' := trimFree fr
  have f : BRow T X (LLL.layout p m d hp bg) (trim h) LLL.copyBasis a.grid
      {a with gram := {a.gram with basis := C}}.grid (loopSteps d (loopSteps m 16)) := by
    rw [← LLL.paintA a C]
    apply tabulateB (LLL.aPlane m d) _ (trim h) Gram.cols Gram.rows a.grid C LLL.copyBasisCell s.rank fc' ?_ E.hT mT
      (by omega) hX
    · intro j i g
      let sh2 := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
        Gram.rows (by decide) (by decide) (by decide) (by decide) m i.val
      have E' := (E.counter Gram.cols (by omega) j.isLt.le).counter Gram.rows mT i.isLt.le
      have ri := Gram.row_index (Gram.cols.env (trim h) d j.val) m i
      have cj : Gram.rows.env (Gram.cols.env (trim h) d j.val) m i.val 16=some (j.val : ℤ) := by
        simp [Gram.rows,Gram.cols,Counter.env]
      let op := (sh2.toSize.outputAt (hp := hp) (bg := fun _ => none) ri cj).left (LLL.auxLayout p m d hp bg)
        (LLL.separated hp bg)
      let gi := ((sh2.toStatic.basisAt (hp := hp) (bg := fun _ => none) ri cj).left
        (SizePass.extra p m d hp (fun _ => none)) (SizePass.separated hp _)).left (LLL.auxLayout p m d hp bg)
          (LLL.separated hp bg)
      have val : g (.inl (.inr (.output i j)))=some (C i j) := by
        rw [show g (.inl (.inr (.output i j)))=_ from (LLL.aPlane m d).off _ _ _ _ (by intros; simp [LLL.aPlane])]
        exact data i j
      exact copyB E' op gi val (wC i j)
    · intro j; obtain ⟨u,v⟩ := fr'
      simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨u,v⟩
  exact ⟨_,recoverB (LLL.copyBasisPath (hp := hp) (bg := bg) sh.static a C data fc fr) f (trim_inc _ _ h)⟩

/-- `LLL.copyU` (the next change back into the current change plane). -/
theorem copyUT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (V : Change d) (data : ∀ i j, a.v i j=some (V i j : ℚ))
    (fc : Gram.Free Gram.cols h) (fr : Gram.Free SizePass.rankRows h) (hd : 0<d) (lim : LLL.limit p m d ≤ T)
    (hX : T.size ≤ X) (wV : ∀ i j, Rational.Width (V i j : ℚ) X) :
    TPath T X LLL.copyU ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store h {a with u := fun i j => some (V i j : ℚ)}.grid) := by
  obtain ⟨_,dT⟩ := limit_bounds hp lim
  have s := (trimShape sh).static
  have E := trimEnv hp bg hd lim hX sh
  have fc' := trimFree fc
  have fr' := trimFree fr
  have f : BRow T X (LLL.layout p m d hp bg) (trim h) LLL.copyU a.grid
      {a with u := fun i j => some (V i j : ℚ)}.grid (loopSteps d (loopSteps d 16)) := by
    rw [← LLL.paintU a (fun i j => (V i j : ℚ))]
    apply tabulateB (LLL.uPlane m d) _ (trim h) Gram.cols SizePass.rankRows a.grid _ LLL.copyUCell s.rank fc' ?_ E.hT
      (by omega) (by omega) hX
    · intro j i g
      let sh2 := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
        SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
      have E' := (E.counter Gram.cols (by omega) j.isLt.le).counter SizePass.rankRows (by omega) i.isLt.le
      have ri : (SizePass.rankRows).env (Gram.cols.env (trim h) d j.val) d i.val 20=some (i.val : ℤ) := by
        simp [SizePass.rankRows,Counter.env]
      have cj : (SizePass.rankRows).env (Gram.cols.env (trim h) d j.val) d i.val 16=some (j.val : ℤ) := by
        simp [SizePass.rankRows,Gram.cols,Counter.env]
      have val : g (.inr (.next i j))=some (V i j : ℚ) := by
        rw [show g (.inr (.next i j))=_ from (LLL.uPlane m d).off _ _ _ _ (by intros; simp [LLL.uPlane])]
        exact data i j
      exact copyB E' (sh2.vAt ri cj) (sh2.uAt ri cj) val (wV i j)
    · intro j; obtain ⟨u,v⟩ := fr'
      simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  exact ⟨_,recoverB (LLL.copyUPath (hp := hp) (bg := bg) sh.static a V data fc fr) f (trim_inc _ _ h)⟩

/-- `LLL.iteration` from its two remaining numerical pieces: the transform
product `LLL.multiply` and the bad-pair choice `LLLCache.code`. The size
reduction and both plane copies are discharged. -/
theorem iterT {T X W p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (A : Mat m d) (U : Change d) (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (frr : Gram.Free SizePass.rankRows h)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T)
    (wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X) (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (mul : TPath T X LLL.multiply ((LLL.layout p m d hp bg).store h (LLL.sizedData A U).grid)
      ((LLL.layout p m d hp bg).store h
        {LLL.sizedData A U with v := fun i j => some (LLL.updated A U i j : ℚ)}.grid))
    (choose : TPath T X LLLCache.code ((LLL.layout p m d hp bg).store h (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp bg).store (Function.update h 29 (some (LLLCache.tagValue (reduceSuffix A 0) : ℤ)))
        (LLL.reducedData A U).grid)) :
    TPath T X LLL.iteration ((LLL.layout p m d hp bg).store h (LLL.initialData A U).grid)
      ((LLL.layout p m d hp bg).store (Function.update h 29 (some (LLLCache.tagValue (reduceSuffix A 0) : ℤ)))
        (LLL.reducedData A U).grid) := by
  let C := reduceSuffix A 0
  let a := LLL.sizedData A U
  let V := LLL.updated A U
  let v (i j : Fin d) := some (V i j : ℚ)
  let b := {a with v := v}
  let c := {b with gram := {b.gram with basis := C}}
  let e := {c with u := v}
  have size := sizePassTrimT hp bg sh A U wd SW fc fp fr hd lim hX mT
  have basis := copyBasisT hp bg sh b C (by intro i j; simp [b,a,LLL.sizedData,SizePass.stage,C]) fc fr hd lim hX mT wC
  have final : e=LLL.reducedData A U := by
    change ⟨e.gram,e.tables,e.u,e.v⟩=LLL.reducedData A U
    rw [show e.gram=Gram.stage C d from LLL.afterCopy A]; rfl
  have current' : TPath T X LLL.copyU ((LLL.layout p m d hp bg).store h c.grid)
      ((LLL.layout p m d hp bg).store h (LLL.reducedData A U).grid) := by
    rw [← final]; exact copyUT hp bg sh c V (fun _ _ => rfl) fc frr hd lim hX wV
  exact size.seq (mul.seq (basis.seq (current'.seq choose)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
