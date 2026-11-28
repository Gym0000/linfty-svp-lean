import LinftySVP.Layered.Impl.ReduceBasis.KernGram

/-! `SizePass.code` (GS table followed by the cached size-reduction pass)
with an explicit budget. The statements repeat `SizeRows`, `SizeRounding`,
`SizeStep`, `SizeDescending`, `SizeColumns` and `SizeTable` with the
explicit count and the address/width bounds. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open Gram (Data Free rows cols prior elem basisCol gsCol resCol sqCell ratioCell productCell)
open SizePass (Tables image layout coeffCell changeCell outputCell rankRows down)
open private SizePass.prefix_value SizePass.suffix_value from LinftySVP.Layered.Impl.ReduceBasis.SizeColumns

/-- Widths of every quantity of the descending reduction of `v` at the
indices `n-1, …, 0`: the residuals, the dot products and their quotients,
the rounded coefficients and the correction products. -/
def DescentWidth {m d} (B : Mat m d) (W : ℕ) : (n : ℕ) → n ≤ d → Point m → Prop
  | 0, _, v => ∀ r, Rational.Width (v r) W
  | k+1, hk, v =>
    (∀ r, Rational.Width (v r) W) ∧
    Rational.Width (v ⬝ᵥ rationalGS B ⟨k,hk⟩) W ∧
    Rational.Width ((v ⬝ᵥ rationalGS B ⟨k,hk⟩)/gsSq B ⟨k,hk⟩) W ∧
    bits (roundingCoefficient B v ⟨k,hk⟩) ≤ W ∧
    (∀ r, Rational.Width ((roundingCoefficient B v ⟨k,hk⟩ : ℚ)*col B ⟨k,hk⟩ r) W) ∧
    DescentWidth B W k (Nat.le_of_succ_le hk) (v-(roundingCoefficient B v ⟨k,hk⟩ : ℚ) • col B ⟨k,hk⟩)

/-- Widths of all quantities stored by `SizePass.code` on `B` with cut `cut`. -/
structure SizeWidth {m d} (B : Mat m d) (cut W : ℕ) : Prop where
  gram : GramWidth B W
  descent : ∀ j : Fin d, cut ≤ j.val → DescentWidth B W j.val j.isLt.le (col B j)
  corr : ∀ j i, bits (suffixCorrections B cut j i) ≤ W
  output : ∀ r j, Rational.Width (reduceSuffix B cut r j) W

def roundedSteps (m W : ℕ) := dotSteps m W+(binSteps W+23)
def stepSteps (m W : ℕ) := roundedSteps m W+(16+axpySteps m W)
def descentSteps (m n W : ℕ) := n*(3+(2+stepSteps m W))+3
def reduceSteps (m d W : ℕ) := 1+(3+(2+descentSteps m d W))
def makeSteps (m d W : ℕ) :=
  loopSteps d 10+(loopSteps m 16+(reduceSteps m d W+((loopSteps d 18+10)+loopSteps m 16)))
/-- The size-reduction pass after the GS table. -/
def cacheSteps (m d W : ℕ) := loopSteps d (makeSteps m d W)
/-- The whole `SizePass.code` on an `m × d` matrix. -/
def sizeSteps (m d W : ℕ) := gramSteps m d W+cacheSteps m d W

theorem Env.gram {T X : ℕ} {p m d : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
    (E : Env T X (layout p m d hp bg) h) (rest : Store) : Env T X (Gram.layout p m d hp rest) h :=
  ⟨E.head,fun k => E.lay (.inl k),E.hT,E.hX⟩

theorem liftB {T X S : ℕ} {p m d : ℕ} {hp : 257 < p} (bg : Store) {h : Headers} {t : Text} {a b : Data m d}
    (tables : Tables m d) (f : ∀ rest, BRow T X (Gram.layout p m d hp rest) h t a.grid b.grid S) :
    BRow T X (layout p m d hp bg) h t (image a tables) (image b tables) S := by
  unfold BRow layout image
  rw [Layout.banks_store,Layout.banks_store]
  exact f _

variable {T X W : ℕ} {p m d r : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem clearB (E : Env T X L h) (s : SizePass.Static p m d r h) (g : Data m d) (t : Tables m d)
    (free : Free rows h) (dT : d ≤ T) :
    BRow T X L h SizePass.clearCoeff (image g t) (image g {t with coeff := fun _ => some 0}) (loopSteps d 10) := by
  let state (i : ℕ) := {t with coeff := Gram.partialVec t.coeff (fun _ => 0) i}
  have loop := counterB rankRows L h (fun i => image g (state i)) d (literal 0 (coeffCell 20)) 10 s.rank
    free.1 free.2 E.hT dT E.hX
  apply (by simpa [state,SizePass.clearCoeff] using loop : _ → _)
  intro i
  have st := s.counter rankRows (by decide) (by decide) d i.val
  have E' := E.counter rankRows dT i.isLt.le
  have idx : rankRows.env h d i.val 20=some (i.val : ℤ) := by simp [rankRows,Counter.env]
  have f := literalB (a := image g (state i.val)) E' (st.coeffAt idx) 0 (bits_le (le_refl _) (by omega) E.hX)
  simpa [SizePass.updateCoeff,state,Gram.partial_step] using f

theorem writeChangeB (E : Env T X L h) (s : SizePass.Static p m d r h) (g : Data m d) (t : Tables m d)
    (j : Fin d) (jv : h 16=some (j.val : ℤ)) (free : Free rows h) (dT : d ≤ T)
    (z : Fin d → ℤ) (coeff : ∀ i, t.coeff i=some (z i : ℚ)) (wz : ∀ i, bits (z i) ≤ X) :
    BRow T X L h SizePass.writeChange (image g t)
      (image g {t with change := Function.update t.change j (fun i => some (if i=j then 1 else -(z i : ℚ)))})
      (loopSteps d 18+10) := by
  let f (i : Fin d) := -(z i : ℚ)
  let state (n : ℕ) := {t with change := Function.update t.change j (Gram.partialVec (t.change j) f n)}
  let mid := {t with change := Function.update t.change j (fun i => some (f i))}
  have loop := counterB rankRows L h (fun k => image g (state k)) d
    (negateCell (coeffCell 20) (changeCell 20 16)) 18 s.rank free.1 free.2 E.hT dT E.hX
  have iter (i : Fin d) :
      BRow T X L (rankRows.env h d i.val) (negateCell (coeffCell 20) (changeCell 20 16))
        (image g (state i.val)) (image g (state (i.val+1))) 18 := by
    have c := s.counter rankRows (by decide) (by decide) d i.val
    have E' := E.counter rankRows dT i.isLt.le
    have ix : rankRows.env h d i.val 20=some (i.val : ℤ) := by simp [rankRows,Counter.env]
    have jx : rankRows.env h d i.val 16=some (j.val : ℤ) := by simp [rankRows,Counter.env,jv]
    have path := negateB (a := image g (state i.val)) E' (c.coeffAt ix) (c.changeAt ix jx) (z i : ℚ) (coeff i)
      ⟨by simpa using wz i,by simpa using bits_le (z := 1) (by norm_num) (by have := E.hT; omega) E.hX⟩
    simpa [SizePass.updateChange,state,Gram.partial_step,f,Function.update_idem] using path
  have whole : BRow T X L h (rankRows.code (negateCell (coeffCell 20) (changeCell 20 16)))
      (image g t) (image g mid) (loopSteps d 18) := by
    simpa [state,mid] using loop iter
  have diag := literalB (a := image g mid) E (s.changeAt jv jv) 1 (bits_le (by norm_num) (by have := E.hT; omega) E.hX)
  have eq : Function.update (fun i => some (f i)) j (some 1)=fun i => some (if i=j then 1 else -(z i : ℚ)) := by
    funext i; by_cases e : i=j <;> simp [f,e]
  refine whole.seq ?_
  simpa [SizePass.updateChange,mid,Function.update_idem,eq] using diag

theorem writeResultB (E : Env T X L h) (s : SizePass.Static p m d r h) (g : Data m d) (t : Tables m d)
    (j : Fin d) (jv : h 16=some (j.val : ℤ)) (free : Free rows h) (mT : m ≤ T)
    (v : Point m) (rv : ∀ i, g.residual i=some (v i)) (wv : ∀ i, Rational.Width (v i) X) :
    BRow T X L h SizePass.writeResult (image g t)
      (image g {t with output := Function.update t.output j (fun i => some (v i))}) (loopSteps m 16) := by
  let state (k : ℕ) := {t with output := Function.update t.output j (Gram.partialVec (t.output j) v k)}
  have loop := counterB rows L h (fun k => image g (state k)) m (copy (elem resCol 20) (outputCell 20 16))
    16 s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,SizePass.writeResult] using loop : _ → _)
  intro i
  have c := s.counter rows (by decide) (by decide) m i.val
  have E' := E.counter rows mT i.isLt.le
  have ix := Gram.row_index h m i
  have jx := (Gram.row_keep h m i 16 (by decide)).trans jv
  let src := (c.toStatic.resAt (hp := hp) (bg := fun _ => none) ix).left (SizePass.extra p m d hp bg)
    (SizePass.separated hp bg)
  have path := copyB (l := L) (a := image g (state i.val)) E' src (c.outputAt ix jx) (q := v i) (rv i) (wv i)
  simpa [SizePass.updateOutput,state,Gram.partial_step,Function.update_idem] using path

theorem roundedRunB {h : Headers} (bg : Store) (E : Env T X (Gram.layout p m d hp bg) h) (wd : Widths m W X)
    (s : Gram.Static p m d h) (a : Data m d) (v : Point m) (i : Fin d) (idx : h 18=some (i.val : ℤ))
    (rv : ∀ t, a.residual t=some (v t)) (gs : ∀ t, a.star i t=some (rationalGS a.basis i t))
    (sq : a.square i=some (gsSq a.basis i)) (wv : ∀ t, Rational.Width (v t) W)
    (wg : ∀ t, Rational.Width (rationalGS a.basis i t) W) (wx : Rational.Width (v ⬝ᵥ rationalGS a.basis i) W)
    (wsq : Rational.Width (gsSq a.basis i) W) (wy : Rational.Width ((v ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i) W)
    (wz : bits (roundingCoefficient a.basis v i) ≤ X) (lim : Gram.limit p m d ≤ T) :
    BRow T X (Gram.layout p m d hp bg) h SizePass.rounded a.grid
      {a with ratio := some ((roundingCoefficient a.basis v i : ℤ) : ℚ)}.grid (roundedSteps m W) := by
  let l := Gram.layout p m d hp bg
  let x := v ⬝ᵥ rationalGS a.basis i
  let y := x/gsSq a.basis i
  let a₁ := {a with ratio := some x}
  let a₂ := {a with ratio := some y}
  have r2 := gramRoom (T := T) (p := p) (m := m) i.val i.isLt lim
  have room : Gram.baseV p m d+m*2+2 ≤ T := by
    unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at *; omega
  have dotRun := dotB (l := l) (a := a.grid) (W := W) E 0 s.n s.resView (s.starView idx) s.ratioAt
    v (rationalGS a.basis i) rv gs wv wg (by dsimp; omega) (by dsimp; omega) wd.dot (width_mono wx wd.le)
  have divRun := binaryB (l := l) (a := a₁.grid) (W := W) E .div s.ratioAt (s.sqAt idx) s.ratioAt
    (show a₁.ratio=some x from rfl) sq wx wsq (width_mono wy wd.le) wd.bin
  have eq : round y=roundingCoefficient a.basis v i := by rw [roundingCoefficient,Gram.norm_dot]
  have roundRun := roundB (l := l) (a := a₂.grid) (W := W) E s.ratioAt s.ratioAt y (show a₂.ratio=some y from rfl)
    wy wd.rnd (by rw [eq]; exact wz)
  have f : BRow T X l h (dot 0 Gram.resCol (Gram.gsCol 18) Gram.ratioCell) a.grid a₁.grid (dotSteps m W) := by
    simpa only [Gram.updateRatio] using dotRun
  have g : BRow T X l h (binary .div Gram.ratioCell (Gram.sqCell 18) Gram.ratioCell) a₁.grid a₂.grid (binSteps W) := by
    simpa only [Gram.updateRatio,Rational.Kind.value,binSteps] using divRun
  exact f.seq (g.seq (by simpa only [Gram.updateRatio,eq] using roundRun))

theorem stepB (E : Env T X L h) (wd : Widths m W X) (s : SizePass.Static p m d r h)
    (a : Data m d) (t : Tables m d) (v : Point m) (i : Fin d) (idx : h 18=some (i.val : ℤ))
    (free : Free rows h) (rv : ∀ j, a.residual j=some (v j))
    (gs : ∀ j, a.star i j=some (rationalGS a.basis i j)) (sq : a.square i=some (gsSq a.basis i))
    (unused : a.ratio=none ∧ a.product=none) (G : GramWidth a.basis W)
    (wv : ∀ t, Rational.Width (v t) W) (wx : Rational.Width (v ⬝ᵥ rationalGS a.basis i) W)
    (wy : Rational.Width ((v ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i) W)
    (wz : bits (roundingCoefficient a.basis v i) ≤ W)
    (wp : ∀ t, Rational.Width ((roundingCoefficient a.basis v i : ℚ)*col a.basis i t) W)
    (wo : ∀ t, Rational.Width ((v-(roundingCoefficient a.basis v i : ℚ) • col a.basis i) t) W)
    (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) :
    let z := roundingCoefficient a.basis v i
    let v' := v-(z : ℚ) • col a.basis i
    BRow T X L h SizePass.stepCode (image a t)
      (image {a with residual := fun j => some (v' j)} {t with coeff := Function.update t.coeff i (some (z : ℚ))})
      (stepSteps m W) := by
  intro z v'
  let b := {a with ratio := some (z : ℚ)}
  let t' := {t with coeff := Function.update t.coeff i (some (z : ℚ))}
  have first := liftB bg t (fun extra => roundedRunB (W := W) extra (E.gram extra) wd s.toStatic a v i idx rv gs sq
    wv (fun t => G.gs i t) wx (G.sq i) wy (wz.trans wd.le) lim)
  have fromRatio : AtCell L h Gram.ratioCell (.inl .ratio) :=
    (s.toStatic.ratioAt (hp := hp) (bg := fun _ => none)).left (SizePass.extra p m d hp bg) (SizePass.separated hp bg)
  have wzW : Rational.Width (z : ℚ) W := ⟨by simpa using wz,by simpa using bits_one.trans_le wd.one⟩
  have wzq : Rational.Width (z : ℚ) X := width_mono wzW wd.le
  have store := copyB (a := image b t) E fromRatio (s.coeffAt idx) (q := (z : ℚ)) rfl wzq
  have stored : BRow T X L h (copy Gram.ratioCell (coeffCell 18)) (image b t) (image b t') 16 := by
    simpa only [SizePass.updateCoeff] using store
  have adjust := liftB bg t' (fun extra => axpyB (W := W) (E.gram extra) wd s.toStatic b .basis i 18
    (by decide) idx free mT v (col a.basis i) (z : ℚ) rv (fun _ => rfl) rfl unused.2 wzW
    (fun t => G.basis t i) wv wp
    (fun t => by simpa [v',Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using width_mono (wo t) wd.le))
  refine (first.seq (stored.seq adjust)).weaken ?_
  clear first stored adjust store wv wx wy wz wp wo wzW wzq G E wd
  apply Gram.grid_le
  intro k x hx; rcases k with k|k
  · cases k <;> simp_all [image,Data.grid,b,v',Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · exact hx

theorem DescentWidth.head {m d} {B : Mat m d} {W : ℕ} : ∀ {n : ℕ} {dim : n ≤ d} {v : Point m},
    DescentWidth B W n dim v → ∀ r, Rational.Width (v r) W
  | 0, _, _, h => h
  | _+1, _, _, h => h.1

theorem descentB (E : Env T X L h) (wd : Widths m W X) (s : SizePass.Static p m d r h)
    (free : Free rows h) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) :
    ∀ (n : ℕ) (dim : n≤d) (a : Data m d) (t : Tables m d) (v : Point m) (rv : ∀ j, a.residual j=some (v j))
      (gs : ∀ i : Fin d, i.val<n → ∀ j, a.star i j=some (rationalGS a.basis i j))
      (sq : ∀ i : Fin d, i.val<n → a.square i=some (gsSq a.basis i))
      (unused : a.ratio=none ∧ a.product=none) (G : GramWidth a.basis W) (DW : DescentWidth a.basis W n dim v),
      BPath T X (down.loop SizePass.stepCode) ((layout p m d hp bg).store (down.env h n) (image a t))
        ((layout p m d hp bg).store (down.env h 0) (image {a with residual := fun j => some (SizePass.remainder a.basis n dim v j)}
          {t with coeff := SizePass.recorded a.basis n dim v t.coeff})) (descentSteps m n W)
  | 0, dim, a, t, v, rv, _, _, _, _, _ => by
    have hv : (fun j => some (v j))=a.residual := funext (fun j => (rv j).symm)
    simpa only [SizePass.remainder_zero,SizePass.recorded_zero,hv,descentSteps,Nat.zero_mul,Nat.zero_add] using
      descentDoneB down L h (image a t) SizePass.stepCode E.hT E.hX
  | k+1, dim, a, t, v, rv, gs, sq, unused, G, DW => by
    let i : Fin d := ⟨k,dim⟩
    let z := roundingCoefficient a.basis v i
    let v' := v-(z : ℚ) • col a.basis i
    let b := {a with residual := fun j => some (v' j)}
    let t' := {t with coeff := Function.update t.coeff i (some (z : ℚ))}
    obtain ⟨wv,wx,wy,wz,wp,DW'⟩ := DW
    have ix : down.env h k 18=some (i.val : ℤ) := by simp [down,Descent.env,i]
    have free' : Free rows (down.env h k) := by
      simpa [Free,rows,down,Descent.env] using free
    have E' := E.descent down (k := k) (by omega)
    have step := stepB E' wd (s.downEnv k) a t v i ix free' rv (gs i (by dsimp [i]; omega))
      (sq i (by dsimp [i]; omega)) unused G wv wx wy wz wp DW'.head lim mT
    have rest := descentB E wd s free lim mT dT k (by omega) b t' v' (fun _ => rfl)
      (fun j lt => gs j (by omega)) (fun j lt => sq j (by omega)) unused G DW'
    have whole := descentMoreB down L k step rest E.hT (by omega) E.hX
    have rem := SizePass.remainder_step a.basis i v
    have coeff := SizePass.recorded_step a.basis i v t.coeff
    dsimp only at rem coeff
    change SizePass.remainder a.basis (k+1) dim v=SizePass.remainder a.basis k (by omega) v' at rem
    change SizePass.recorded a.basis (k+1) dim v t.coeff=SizePass.recorded a.basis k (by omega) v' t'.coeff at coeff
    rw [rem,coeff]
    exact whole.mono (by unfold descentSteps; rw [Nat.succ_mul]; omega)

theorem reduceIfB (E : Env T X L h) (wd : Widths m W X) (s : SizePass.Static p m d r h) (B : Mat m d)
    (t : Tables m d) (j : Fin d) (jv : h 16=some (j.val : ℤ)) (fresh : h 18=none) (free : Free rows h)
    (SW : SizeWidth B r W) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) (rT : r ≤ T) :
    let g := Gram.stage B d
    let init := {g with residual := fun i => some (B i j)}
    let out := {g with residual := fun i => some (reduceSuffix B r i j)}
    BRow T X L h SizePass.maybeReduce (image init {t with coeff := fun _ => some 0})
      (image out {t with coeff := fun i => some ((suffixCorrections B r j i : ℤ) : ℚ)}) (reduceSteps m d W) := by
  intro g init out
  have hX := E.hX
  apply testLessB L h _ 16 14 (j.val : ℤ) (r : ℤ) jv s.threshold E.hT (bits_le (by omega) (by omega) hX)
    (bits_le (by omega) (by omega) hX) (bits_neg_le (T := T) (by rw [abs_le]; constructor <;> omega) hX)
  · intro less
    have lt : j.val<r := by exact_mod_cast less
    have ve := SizePass.prefix_value B r j lt
    have entry (i : Fin m) : reduceSuffix B r i j=B i j := congrFun ve i
    have sk := BPath.skip (T := T) (X := X) ((layout p m d hp bg).store h (image init {t with coeff := fun _ => some 0}))
    simpa [out,init,entry,suffixCorrections,lt] using sk.mono (Nat.zero_le (2+descentSteps m d W))
  · intro large
    have le : ¬j.val<r := by exact_mod_cast large
    have loop := descentB E wd s free lim mT dT j.val j.isLt.le init {t with coeff := fun _ => some 0}
      (col B j) (fun _ => rfl) (by intro i _ x; simp [init,g,Gram.stage,i.isLt])
      (by intro i _; simp [init,g,Gram.stage,i.isLt]) ⟨rfl,rfl⟩ SW.gram (SW.descent j (by omega))
    have cert := descentCloseB down L j.val jv fresh E.hT (by omega) E.hX loop
    have val (x : Fin m) : reduceSuffix B r x j=SizePass.remainder B j.val j.isLt.le (col B j) x :=
      congrFun (SizePass.suffix_value B r j le) x
    have mono : 2+descentSteps m j.val W ≤ 2+descentSteps m d W := by
      unfold descentSteps; have := Nat.mul_le_mul_right (3+(2+stepSteps m W)) (show j.val ≤ d by omega); omega
    simpa only [out,init,g,Gram.stage,SizePass.recorded_from_zero,val,suffixCorrections,if_neg le,
      SizePass.columnCode] using cert.mono mono

theorem makeColumnB (E : Env T X L h) (wd : Widths m W X) (s : SizePass.Static p m d r h) (B : Mat m d)
    (t : Tables m d) (j : Fin d) (jv : h 16=some (j.val : ℤ)) (fresh : h 18=none) (free : Free rows h)
    (SW : SizeWidth B r W) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) (rT : r ≤ T) :
    let g := Gram.stage B d
    let out : Tables m d := ⟨fun _ => none,
      Function.update t.change j (fun i => some (sizeReductionChange B r i j : ℚ)),
      Function.update t.output j (fun i => some (reduceSuffix B r i j))⟩
    BRow T X L h SizePass.makeColumn (image g t) (image g out) (makeSteps m d W) := by
  intro g out
  let t₀ := {t with coeff := fun _ => some 0}
  let t₁ := {t with coeff := fun i => some (suffixCorrections B r j i : ℚ)}
  let g₁ := {g with residual := fun i => some (reduceSuffix B r i j)}
  let t₂ := {t₁ with change := Function.update t.change j (fun i => some (if i=j then 1 else -(suffixCorrections B r j i : ℚ)))}
  have clear := clearB E s g t free dT
  have load := liftB bg t₀ (fun rest => initVectorB (E.gram rest) s.toStatic g j 16 (by decide) jv free mT
    (fun r => width_mono (SW.gram.basis r j) wd.le))
  have trySize := reduceIfB E wd s B t j jv fresh free SW lim mT dT rT
  have change := writeChangeB E s g₁ t₁ j jv free dT (suffixCorrections B r j) (fun _ => rfl)
    (fun i => (SW.corr j i).trans wd.le)
  have output := writeResultB E s g₁ t₂ j jv free mT (col (reduceSuffix B r) j) (fun _ => rfl)
    (fun i => width_mono (SW.output i j) wd.le)
  refine (clear.seq (load.seq (trySize.seq (change.seq output)))).weaken ?_
  clear clear load trySize change output SW E wd
  apply Gram.grid_le
  intro k q hx
  rcases k with k|k
  · cases k <;> simp_all [image,g₁,g,Gram.stage,Data.grid]
  · cases k <;> simp_all [image,SizePass.Tables.grid,out,t₂,t₁,SizePass.change_value,col]

theorem fromCacheB (E : Env T X L h) (wd : Widths m W X) (s : SizePass.Static p m d r h) (B : Mat m d)
    (fc : Free cols h) (ix : h 18=none) (fr : Free rows h) (SW : SizeWidth B r W)
    (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) (rT : r ≤ T) :
    let g := Gram.stage B d
    BRow T X L h SizePass.fromCache (image g (SizePass.stage B r 0)) (image g (SizePass.stage B r d))
      (cacheSteps m d W) := by
  intro g
  apply counterB cols L h (fun k => image g (SizePass.stage B r k)) d SizePass.makeColumn (makeSteps m d W)
    s.rank fc.1 fc.2 E.hT dT E.hX
  intro j
  let hh := cols.env h d j.val
  have sj := s.counter cols (by decide) (by decide) d j.val
  have E' := E.counter cols dT j.isLt.le
  have free : Free rows hh := by simpa [Free,rows,hh,cols,Counter.env] using fr
  have jv : hh 16=some (j.val : ℤ) := by simp [hh,cols,Counter.env]
  have fresh : hh 18=none := by simp [hh,cols,Counter.env,ix]
  have f := makeColumnB E' wd sj B (SizePass.stage B r j.val) j jv fresh free SW lim mT dT rT
  refine f.weaken ?_
  clear f E E' SW wd
  apply Gram.grid_le
  intro key q hx
  rcases key with k|k
  · exact hx
  · cases k with
    | coeff i => exact hx
    | change i t | output i t =>
      by_cases eq : t=j
      · subst t; simpa [image,SizePass.stage,SizePass.Tables.grid] using hx
      · have ne : t.val≠j.val := fun e => eq (Fin.ext e)
        simpa [image,SizePass.stage,SizePass.Tables.grid,eq,(by omega),le_iff_lt_or_eq,ne] using hx

theorem sizeHeadOK {p m d cut : ℕ} (lim : SizePass.limit p m d ≤ T) (cT : cut ≤ T) :
    HeadOK T (SizePass.headers p m d cut) := by
  intro q z hz
  unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV
    Gram.baseS Gram.baseG at lim
  unfold SizePass.headers Gram.headers at hz
  split at hz <;> (try split at hz) <;> simp only [Option.some.injEq,reduceCtorEq] at hz <;> subst hz <;>
    refine ⟨_,rfl,?_⟩ <;>
    (try simp only [SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,
      Gram.baseS,Gram.baseG]) <;> omega

theorem sizeEnv {p m d cut : ℕ} (hp : 257 < p) (bg : Store) (lim : SizePass.limit p m d ≤ T) (cT : cut ≤ T)
    (hX : T.size ≤ X) : Env T X (layout p m d hp bg) (SizePass.headers p m d cut) := by
  refine ⟨sizeHeadOK lim cT,?_,?_,hX⟩
  · intro k; have := (SizePass.bounds hp bg k).2; omega
  · unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ
      Gram.baseV Gram.baseS Gram.baseG at lim
    omega

/-- `SizePass.code` with its explicit budget. -/
theorem sizePassB (hp : 257 < p) (bg : Store) (B : Mat m d) (cut : ℕ) (wd : Widths m W X)
    (SW : SizeWidth B cut W) (lim : SizePass.limit p m d ≤ T) (cT : cut ≤ T) (hX : T.size ≤ X) :
    BRow T X (layout p m d hp bg) (SizePass.headers p m d cut) SizePass.code
      (image (Gram.Data.start B) (SizePass.stage B cut 0)) (image (Gram.stage B d) (SizePass.stage B cut d))
      (sizeSteps m d W) := by
  have E := sizeEnv (T := T) (X := X) hp bg lim cT hX
  let s := SizePass.Static.initial p m d cut
  have fc : Free cols (SizePass.headers p m d cut) := ⟨rfl,rfl⟩
  have fr : Free rows (SizePass.headers p m d cut) := ⟨rfl,rfl⟩
  have limG : Gram.limit p m d ≤ T := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at lim; omega
  have mT : m ≤ T := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV
      Gram.baseS Gram.baseG at lim; omega
  have dT : d ≤ T := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV
      Gram.baseS Gram.baseG at lim; omega
  have start : Gram.Data.start B=Gram.stage B 0 := by simp [Gram.Data.start,Gram.stage]
  have tb : ∀ rest, BRow T X (Gram.layout p m d hp rest) (SizePass.headers p m d cut) Gram.code
      (Gram.Data.start B).grid (Gram.stage B d).grid (gramSteps m d W) := fun rest => by
    rw [start]; exact tableB (E.gram rest) wd s.toStatic B fc ⟨rfl,rfl⟩ fr SW.gram limG mT dT
  have g := liftB bg (SizePass.stage B cut 0) tb
  exact g.seq (fromCacheB E wd s B fc rfl fr SW limG mT dT cT)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
