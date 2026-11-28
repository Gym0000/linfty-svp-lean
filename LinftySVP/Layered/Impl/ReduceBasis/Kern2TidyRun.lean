import LinftySVP.Layered.Impl.ReduceBasis.Kern2Tidy
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLMul
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLPass
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLBill

/-! Window safety of `SlideTidy.code` (`TidySafe`) from explicit word widths:
descriptor prefix, the four meters, the in-arena product `SlideApply.code`,
the size reduction, the transform product, both plane copies and the final
fee arithmetic. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

/-- `SlideTidy.measure t`: the meter `t` and the running width sum. -/
theorem measureT {T X : ℕ} {t : Text} {p m d w n : ℕ} {Kt : Type} (l : Layout Kt) (a : Grid Kt) (hT : 257 ≤ T)
    (ww : bits (w : ℤ) ≤ X) (wn : bits (n : ℤ) ≤ X)
    (measured : TPath T X t (l.store (SlideTidy.sumHeaders p m d w) a)
      (l.store (Function.update (SlideTidy.sumHeaders p m d w) 50 (some (n : ℤ))) a)) :
    TPath T X (SlideTidy.measure t) (l.store (SlideTidy.sumHeaders p m d w) a)
      (l.store (SlideTidy.sumHeaders p m d (w+n)) a) := by
  let g := Function.update (SlideTidy.sumHeaders p m d w) (50 : Port) (some (n : ℤ))
  have e60 : g 60=some (w : ℤ) := by simp [g,SlideTidy.sumHeaders]
  have e50 : g 50=some (n : ℤ) := by simp [g]
  have ok : defined [.add 60 60 50] g := by simp [defined,Arith.ready,g,SlideTidy.sumHeaders]
  have bd : ArithBd X [.add 60 60 50] g := by
    simp only [ArithBd,e60,e50,Option.getD_some]
    exact ⟨⟨ww,wn⟩,trivial⟩
  have add := TPath.ofB (arithB l a hT [.add 60 60 50] g ok bd)
  refine (measured.seq add).weaken (headers_inc _ _ ?_)
  intro b z hz
  by_cases b₁ : b=60 <;> by_cases b₂ : b=50
  all_goals simp_all [result,Arith.update,Arith.val,Arith.dst,g,SlideTidy.sumHeaders,Function.update_apply,
    LLL.headers,SizePass.headers,Gram.headers]

/-- `SlideTidy.changeBasis` (in-arena product `B·U` and copy back). -/
theorem changeBasisT {T X W p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (B : Mat m d) (U : Change d) (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h)
    (fresh : h 30=none ∧ h 31=none) (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T)
    (wb : ∀ r k, Rational.Width (B r k) W) (wu : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ X) (wr : ∀ r j, Rational.Width (applyChange B U r j) X) :
    TPath T X SlideTidy.changeBasis ((LLL.layout p m d hp bg).store h (LLL.initialData B U).grid)
      ((LLL.layout p m d hp bg).store h (LLL.initialData (applyChange B U) U).grid) := by
  let a := LLL.initialData B U
  let A := applyChange B U
  let b := {a with tables := {a.tables with output := fun j r => some (A r j)}}
  have s' := (trimShape sh).static
  have E := trimEnv hp bg hd lim hX sh
  have mul := applyCodeB (T := T) (X := X) (W := W) E s' a U (fun _ _ => rfl) (trimFree fc) (trimFree fr)
    ⟨trim_of_none fresh.1,trim_of_none fresh.2⟩ wb wu hD wr lim
  have cp := copyBasisT hp bg (trimShape sh) b A (fun _ _ => rfl) (trimFree fc) (trimFree fr) hd lim hX mT wr
  have f : TPath T X SlideTidy.changeBasis ((LLL.layout p m d hp bg).store (trim h) a.grid)
      ((LLL.layout p m d hp bg).store (trim h) {b with gram := {b.gram with basis := A}}.grid) :=
    (TPath.ofB mul).seq cp
  exact recoverT (SlideTidy.changeBasisPath (hp := hp) (bg := bg) sh.static B U fc fr fresh) f (trim_inc _ _ h)

/-- `SlideTidy.reduceChange` (size reduction, transform product, copy). -/
theorem reduceChangeT {T X W W' p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (A : Mat m d) (U : Change d) (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (frr : Gram.Free SizePass.rankRows h) (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T)
    (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W') (rw' : ∀ i j, Rational.Width (sizeReductionChange A 0 i j : ℚ) W')
    (hD : 1+d*(2*W'+1) ≤ X) :
    TPath T X SlideTidy.reduceChange ((LLL.layout p m d hp bg).store h (LLL.initialData A U).grid)
      ((LLL.layout p m d hp bg).store h (LLL.initialData A (LLL.updated A U)).grid) := by
  let a := LLL.sizedData A U
  let V := LLL.updated A U
  let b := {a with v := fun i j => some (V i j : ℚ)}
  have size := sizePassTrimT hp bg sh A U wd SW fc fp fr hd lim hX mT
  have mul := multiplyT hp bg sh a U (sizeReductionChange A 0) (fun _ _ => rfl)
    (by intro i j; simp [a,LLL.sizedData,SizePass.stage]) fc frr hd lim hX uw rw' hD (fun i j => wV i j)
  refine (size.seq (mul.seq (copyUT hp bg sh b V (fun _ _ => rfl) fc frr hd lim hX wV))).weaken ?_
  apply Gram.grid_le
  exact SlideTidy.keepInputs _ _ _ rfl (fun _ _ => rfl)

/-- The final fee arithmetic of tidy. -/
theorem finishT {T X : ℕ} {p m d : ℕ} (l : Layout (LLL.Key m d)) (a : Grid (LLL.Key m d)) (w : ℕ) (hT : 257 ≤ T)
    (ww : bits (w : ℤ) ≤ X) (wF : bits ((arithmeticFee w : ℕ) : ℤ) ≤ X) :
    TPath T X SlideTidy.finishCode (l.store (SlideTidy.sumHeaders p m d w) a)
      (l.store (SlideTidy.outHeaders p m d w) a) := by
  let h := SlideTidy.sumHeaders p m d w
  have width : h 60=some (w : ℤ) := rfl
  have zero : h 3=some 0 := rfl
  have ok : defined SlideTidy.finishOps h := by
    simp [SlideTidy.finishOps,defined,Arith.ready,Arith.update,Arith.dst,Function.update_apply,width,zero]
  have x1 : (1 : ℤ) ≤ (w : ℤ)+2 := by omega
  have p1 : (w : ℤ)+2 ≤ ((w : ℤ)+2)^2 := by nlinarith
  have p2 : ((w : ℤ)+2)^2 ≤ ((w : ℤ)+2)^4 := pow_le_pow_right₀ x1 (by norm_num)
  have p3 : ((w : ℤ)+2)^4 ≤ ((w : ℤ)+2)^8 := pow_le_pow_right₀ x1 (by norm_num)
  have p0 : (0 : ℤ) ≤ ((w : ℤ)+2)^8 := by positivity
  have big : ((arithmeticFee w : ℕ) : ℤ)=64*((w : ℤ)+2)^8 := by
    simp only [arithmeticFee]; push_cast; ring
  have bd : ArithBd X SlideTidy.finishOps h := by
    simp [SlideTidy.finishOps,ArithBd,Arith.update,Arith.val,Arith.dst,width,zero,Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact ww
      | exact nat_bits_le (by positivity) (by rw [big]; nlinarith [p1,p2,p3,p0]) wF
  have run := TPath.ofB (arithB l a hT SlideTidy.finishOps h ok bd)
  exact recoverT (SlideTidy.finishPath (p := p) l a w) run (fun _ _ x => x)

/-- `TidySafe` from explicit word widths: the whole tidy kernel is a
bounded path in every window above `LLL.limit` with these widths. -/
theorem tidyT {T X W W₂ W₃ p m d : ℕ} (hp : 257<p) (B : Mat m d) (U : Change d)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X) (mT : m ≤ T)
    (wB : ∀ i j, Rational.Width (B i j) X) (wA : ∀ i j, Rational.Width (applyChange B U i j) X)
    (wU : ∀ i j, Rational.Width (U i j : ℚ) X)
    (wV : ∀ i j, Rational.Width (LLL.updated (applyChange B U) U i j : ℚ) X)
    (wb : ∀ r k, Rational.Width (B r k) W) (wu : ∀ k j, Rational.Width (U k j : ℚ) W) (hD : 1+d*(2*W+1) ≤ X)
    (wd : Widths m W₂ X) (SW : SizeWidth (applyChange B U) 0 W₂)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W₃)
    (rw' : ∀ i j, Rational.Width (sizeReductionChange (applyChange B U) 0 i j : ℚ) W₃) (hD₃ : 1+d*(2*W₃+1) ≤ X)
    (wcost : bits ((SlideTidy.costArg B U : ℕ) : ℤ) ≤ X)
    (wfee : bits ((arithmeticFee (SlideTidy.costArg B U) : ℕ) : ℤ) ≤ X) :
    TPath T X SlideTidy.code
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store (SlideTidy.outHeaders p m d (SlideTidy.costArg B U))
        (LLL.onlyU (C5.tidy B U).out)) := by
  let L := LLL.layout p m d hp (fun _ => none)
  let A := applyChange B U
  let V := LLL.updated A U
  let b := C5.width B
  let ba := b+C5.width A
  let bau := ba+C5.width (intMatrixRat U)
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  have cost : ((SlideTidy.costArg B U : ℕ) : ℤ)=(b : ℤ)+C5.width A+C5.width (intMatrixRat U)+C5.width (intMatrixRat V) := by
    simp only [SlideTidy.costArg,b,A,V]; push_cast; ring
  have q1 : (0 : ℤ) ≤ (C5.width A : ℤ) := by positivity
  have q2 : (0 : ℤ) ≤ (C5.width (intMatrixRat U) : ℤ) := by positivity
  have q3 : (0 : ℤ) ≤ (C5.width (intMatrixRat V) : ℤ) := by positivity
  have q0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
  have small (z : ℕ) (le : (z : ℤ) ≤ (SlideTidy.costArg B U : ℤ)) : bits (z : ℤ) ≤ X :=
    small_bits (by positivity) le wcost
  have shp (t : ℕ) : LLL.Shape p m d (SlideTidy.sumHeaders p m d t) :=
    (LLL.Shape.initial p m d).set 60 (by simp [LLL.ShapeSlot]) (t : ℤ)
  have prep := TPath.ofB (prepareB L (LLL.initialData B U).grid p m d hp lim hX)
  have init : TPath T X SlideTidy.start (L.store (LLL.headers p m d) (LLL.initialData B U).grid)
      (L.store (SlideTidy.sumHeaders p m d 0) (LLL.initialData B U).grid) :=
    TPath.ofB (arithB L (LLL.initialData B U).grid hT [.lit 60 0] (LLL.headers p m d) (by simp [defined,Arith.ready])
      (by simp only [ArithBd]; exact ⟨small 0 (by rw [cost]; push_cast; omega),trivial⟩))
  have wb₁ := measureT L (LLL.initialData B U).grid hT (w := 0) (n := b) (small 0 (by rw [cost]; push_cast; omega))
    (small b (by rw [cost]; omega))
    (basisMeterT hp (fun _ => none) (shp 0) (LLL.initialData B U) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two mT wB
      (small b (by rw [cost]; omega)))
  simp only [Nat.zero_add] at wb₁
  have applyU := changeBasisT hp (fun _ => none) (shp b) B U ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX mT wb wu hD wA
  have wa := measureT L (LLL.initialData A U).grid hT (w := b) (n := C5.width A) (small b (by rw [cost]; omega))
    (small _ (by rw [cost]; omega))
    (basisMeterT hp (fun _ => none) (shp b) (LLL.initialData A U) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two mT wA
      (small (C5.width A) (by rw [cost]; omega)))
  have wu₁ := measureT L (LLL.initialData A U).grid hT (w := ba) (n := C5.width (intMatrixRat U))
    (small ba (by rw [cost]; push_cast; omega)) (small _ (by rw [cost]; omega))
    (changeMeterT hp (fun _ => none) (shp ba) (LLL.initialData A U) U (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two
      wU (small _ (by rw [cost]; omega)))
  have reduce := reduceChangeT hp (fun _ => none) (shp bau) A U wd SW ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX mT wV uw rw' hD₃
  have wv := measureT L (LLL.initialData A V).grid hT (w := bau) (n := C5.width (intMatrixRat V))
    (small bau (by rw [cost]; push_cast; omega)) (small _ (by rw [cost]; omega))
    (changeMeterT hp (fun _ => none) (shp bau) (LLL.initialData A V) V (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two
      wV (small _ (by rw [cost]; omega)))
  have last := finishT (p := p) L (LLL.initialData A V).grid (SlideTidy.costArg B U) hT wcost wfee
  have last' := last.weaken (LLL.returnU hp (fun _ => none) (LLL.initialData A V) V (fun _ _ => rfl))
  rw [SlideTidy.model]
  exact prep.seq (init.seq (wb₁.seq (applyU.seq (wa.seq (wu₁.seq (reduce.seq (wv.seq last')))))))

/-- `TidySafe` in the public window from the explicit widths. -/
theorem tidySafe {W W₂ W₃ p m d : ℕ} (w : Window) (hp : 257<p) (B : Mat m d) (U : Change d)
    (hd : 0<d) (lim : LLL.limit p m d ≤ w.hi) (two : 2 ≤ (w.env 0).width) (mT : m ≤ w.hi)
    (wB : ∀ i j, Rational.Width (B i j) (w.env 0).width) (wA : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width)
    (wU : ∀ i j, Rational.Width (U i j : ℚ) (w.env 0).width)
    (wV : ∀ i j, Rational.Width (LLL.updated (applyChange B U) U i j : ℚ) (w.env 0).width)
    (wb : ∀ r k, Rational.Width (B r k) W) (wu : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wd : Widths m W₂ (w.env 0).width) (SW : SizeWidth (applyChange B U) 0 W₂)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W₃)
    (rw' : ∀ i j, Rational.Width (sizeReductionChange (applyChange B U) 0 i j : ℚ) W₃)
    (hD₃ : 1+d*(2*W₃+1) ≤ (w.env 0).width)
    (wcost : bits ((SlideTidy.costArg B U : ℕ) : ℤ) ≤ (w.env 0).width)
    (wfee : bits ((arithmeticFee (SlideTidy.costArg B U) : ℕ) : ℤ) ≤ (w.env 0).width) :
    TidySafe w p hp B U :=
  tidySafe_of_T w p hp B U (tidyT hp B U hd lim (window_bits w) two mT wB wA wU wV wb wu hD wd SW uw rw' hD₃
    wcost wfee)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
