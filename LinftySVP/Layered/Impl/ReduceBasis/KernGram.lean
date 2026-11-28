import LinftySVP.Layered.Impl.ReduceBasis.KernBudget

/-! The Gram--Schmidt table with an explicit budget. Each statement repeats
the functional path of `GramRows`, `GramAxpy`, `GramProjection` and
`GramTable`, now carrying the explicit step count and the address/width
bounds; the stored values are those already proved there. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open Gram (Data Static Free rows cols prior elem basisCol gsCol resCol sqCell ratioCell productCell)

/-- The global width relations: entries have at most `W` bits, operands at most `X`. -/
structure Widths (m W X : ℕ) : Prop where
  one : 1 ≤ W
  le : W ≤ X
  bin : 2*W+1 ≤ X
  dot : 1+m*(2*W+1) ≤ X
  rnd : 3*W+2 ≤ X

/-- Widths of every quantity stored by the GS table of `B`: the input, the
GS vectors and squared lengths, the partial projections, the projection
coefficients (before and after the division) and the correction products. -/
structure GramWidth {m d} (B : Mat m d) (W : ℕ) : Prop where
  basis : ∀ r j, Rational.Width (B r j) W
  gs : ∀ j r, Rational.Width (rationalGS B j r) W
  sq : ∀ j, Rational.Width (gsSq B j) W
  resid : ∀ (j : Fin d) (k : ℕ), k ≤ j.val → ∀ r, Rational.Width (Gram.projectedPrefix B (col B j) k r) W
  dotv : ∀ (j i : Fin d), i.val < j.val → Rational.Width (col B j ⬝ᵥ rationalGS B i) W
  ratio : ∀ (j i : Fin d), i.val < j.val → Rational.Width ((col B j ⬝ᵥ rationalGS B i)/gsSq B i) W
  prod : ∀ (j i : Fin d), i.val < j.val → ∀ r,
    Rational.Width ((col B j ⬝ᵥ rationalGS B i)/gsSq B i*rationalGS B i r) W

theorem bits_one : bits (1 : ℤ)=1 := by norm_num [FasterSVP.RAM.bits,Nat.size_one]

def binSteps (W : ℕ) := 92+60*W
def axpySteps (m W : ℕ) := loopSteps m (binSteps W+binSteps W)
def coefSteps (m W : ℕ) := dotSteps m W+binSteps W
def projSteps (m n W : ℕ) := loopSteps m 16+loopSteps n (coefSteps m W+axpySteps m W)
def columnSteps (m d W : ℕ) := projSteps m d W+(loopSteps m 16+dotSteps m W)
/-- The whole GS table of an `m × d` matrix. -/
def gramSteps (m d W : ℕ) := loopSteps d (columnSteps m d W)

theorem loopSteps_mono {n n' S S' : ℕ} (hn : n ≤ n') (hS : S ≤ S') : loopSteps n S ≤ loopSteps n' S' := by
  unfold loopSteps; have := Nat.mul_le_mul hn (Nat.add_le_add_right hS 6); omega

variable {T X W : ℕ} {bg : Store} {p m d : ℕ} {hp : 257<p} {h : Headers}
local notation "L" => Gram.layout p m d hp bg

theorem initVectorB (E : Env T X L h) (s : Static p m d h) (a : Data m d) (j : Fin d) (b : Port)
    (hb : b.val<20) (hj : h b=some (j.val : ℤ)) (free : Free rows h) (mT : m ≤ T)
    (wb : ∀ r, Rational.Width (a.basis r j) X) :
    BRow T X L h (Gram.initVector b) a.grid {a with residual := fun r => some (a.basis r j)}.grid
      (loopSteps m 16) := by
  let state (i : ℕ) : Data m d := {a with residual := Gram.partialVec a.residual (fun r => a.basis r j) i}
  have loop := counterB rows L h (fun i => (state i).grid) m (copy (elem (basisCol b) 20) (elem resCol 20))
    16 s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,Gram.initVector] using loop : _ → _)
  intro r
  have st := s.counter rows (by decide) (by decide) m r.val
  have jr := (Gram.row_keep h m r b hb).trans hj
  have E' := E.counter rows mT r.isLt.le
  have path := copyB (a := (state r.val).grid) E' (st.basisAt (hp := hp) (bg := bg) (Gram.row_index h m r) jr)
    (st.resAt (Gram.row_index h m r)) (q := a.basis r j) rfl (wb r)
  simpa only [Gram.updateRes,state,Gram.partial_step] using path

theorem saveVectorB (E : Env T X L h) (s : Static p m d h) (a : Data m d) (j : Fin d) (b : Port)
    (hb : b.val<20) (hj : h b=some (j.val : ℤ)) (free : Free rows h) (mT : m ≤ T)
    (v : Fin m → ℚ) (rv : ∀ r, a.residual r=some (v r)) (wv : ∀ r, Rational.Width (v r) X) :
    BRow T X L h (Gram.saveVector b) a.grid {a with star := Function.update a.star j (fun r => some (v r))}.grid
      (loopSteps m 16) := by
  let state (i : ℕ) : Data m d :=
    {a with star := Function.update a.star j (Gram.partialVec (a.star j) v i)}
  have loop := counterB rows L h (fun i => (state i).grid) m (copy (elem resCol 20) (elem (gsCol b) 20))
    16 s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,Gram.saveVector] using loop : _ → _)
  intro r
  have st := s.counter rows (by decide) (by decide) m r.val
  have jr := (Gram.row_keep h m r b hb).trans hj
  have E' := E.counter rows mT r.isLt.le
  have path := copyB (a := (state r.val).grid) E' (st.resAt (hp := hp) (bg := bg) (Gram.row_index h m r))
    (st.starAt (Gram.row_index h m r) jr) (rv r) (wv r)
  simpa [Gram.updateStar,state,Gram.partial_step,Function.update_idem] using path

theorem axpyB (E : Env T X L h) (wd : Widths m W X) (s : Static p m d h) (a : Data m d) (src : Gram.Source)
    (j : Fin d) (b : Port) (hb : b.val < 20) (hj : h b=some (j.val : ℤ)) (free : Free rows h) (mT : m ≤ T)
    (v g : Fin m → ℚ) (q : ℚ) (rv : ∀ r, a.residual r=some (v r))
    (sg : ∀ r, a.grid (src.key r j)=some (g r)) (ratio : a.ratio=some q) (tmp : a.product=none)
    (wq : Rational.Width q W) (wg : ∀ r, Rational.Width (g r) W) (wv : ∀ r, Rational.Width (v r) W)
    (wp : ∀ r, Rational.Width (q*g r) W) (wo : ∀ r, Rational.Width (v r-q*g r) X) :
    BRow T X L h (Gram.axpy src b) a.grid {a with residual := fun r => some (v r-q*g r)}.grid (axpySteps m W) := by
  let f (r : Fin m) := v r-q*g r
  let state (n : ℕ) : Data m d := {a with residual := Gram.partialVec a.residual f n}
  have loop := counterB rows L h (fun i => (state i).grid) m (Gram.axpyRow src b) (binSteps W+binSteps W)
    s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,f,Gram.axpy] using loop : _ → _)
  intro r
  let c := rows.env h m r.val
  have st := s.counter rows (by decide) (by decide) m r.val
  have E' := E.counter rows mT r.isLt.le
  have jr := (Gram.row_keep h m r b hb).trans hj
  let e := st.resAt (hp := hp) (bg := bg) (Gram.row_index h m r)
  let now := state r.val
  have gs : now.grid (src.key r j)=some (g r) := by cases src <;> exact sg r
  have prod := binaryB (a := now.grid) (W := W) E' .mul (st.ratioAt (hp := hp) (bg := bg))
    (src.atCell st (Gram.row_index h m r) jr) st.productAt ratio gs wq (wg r) (width_mono (wp r) wd.le) wd.bin
  let mid := {now with product := some (q*g r)}
  have first : BRow T X L c (binary .mul ratioCell (elem (src.column b) 20) productCell) now.grid mid.grid
      (binSteps W) := by simpa only [Rational.Kind.value,Gram.updateProduct,binSteps] using prod
  have old : mid.grid (.residual r)=some (v r) := by simp [mid,now,state,Data.grid,Gram.partialVec,rv]
  have sub := binaryB (a := mid.grid) (W := W) E' .sub e st.productAt e old
    (show mid.product=some (q*g r) from rfl) (wv r) (wp r) (wo r) wd.bin
  refine (first.seq sub).weaken ?_
  apply Gram.grid_le
  intro k x hx
  rw [Gram.updateRes]
  cases k <;> simp_all [mid,now,state,Data.grid,Gram.partial_step,Rational.Kind.value,f]

theorem gramRoom {p m d : ℕ} (j : ℕ) (hj : j<d) (lim : Gram.limit p m d ≤ T) :
    p+2*j+m*(2*d)+2 ≤ T ∧ Gram.baseG p m d+2*j+m*(2*d)+2 ≤ T := by
  have e : m*(2*d)=2*(m*d) := by ring
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at *
  constructor <;> omega

theorem coefficientB (E : Env T X L h) (wd : Widths m W X) (s : Static p m d h) (a : Data m d) (j i : Fin d)
    (hj : h 16=some (j.val : ℤ)) (hi : h 18=some (i.val : ℤ))
    (gs : ∀ r, a.star i r=some (rationalGS a.basis i r)) (sq : a.square i=some (gsSq a.basis i))
    (wb : ∀ r, Rational.Width (a.basis r j) W) (wg : ∀ r, Rational.Width (rationalGS a.basis i r) W)
    (wx : Rational.Width (col a.basis j ⬝ᵥ rationalGS a.basis i) W) (wsq : Rational.Width (gsSq a.basis i) W)
    (wy : Rational.Width ((col a.basis j ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i) X)
    (lim : Gram.limit p m d ≤ T) :
    BRow T X L h Gram.coefficient a.grid
      {a with ratio := some ((col a.basis j ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i)}.grid (coefSteps m W) := by
  let x := col a.basis j ⬝ᵥ rationalGS a.basis i
  let mid := {a with ratio := some x}
  have r1 := gramRoom (T := T) (p := p) (m := m) j.val j.isLt lim
  have r2 := gramRoom (T := T) (p := p) (m := m) i.val i.isLt lim
  have fd := dotB (a := a.grid) (W := W) E 0 s.n (s.basisView (hp := hp) (bg := bg) hj) (s.starView hi) s.ratioAt
    (col a.basis j) (rationalGS a.basis i) (fun _ => rfl) gs (fun r => wb r) wg (by dsimp; omega)
    (by dsimp; omega) wd.dot (width_mono wx wd.le)
  have f : BRow T X L h (dot 0 (basisCol 16) (gsCol 18) ratioCell) a.grid mid.grid (dotSteps m W) := by
    simpa only [Gram.updateRatio] using fd
  have div := binaryB (l := L) (a := mid.grid) (W := W) E .div s.ratioAt (s.sqAt hi) s.ratioAt
    (show mid.ratio=some x from rfl) sq wx wsq wy wd.bin
  exact f.seq (by simpa only [Gram.updateRatio,Rational.Kind.value,binSteps] using div)

theorem projectionB (E : Env T X L h) (wd : Widths m W X) (s : Static p m d h) (a : Data m d) (j : Fin d)
    (n : ℕ) (le : n≤d) (c : Counter) (ci : c.index=18) (cl : c.left=19)
    (len : h c.length=some (n : ℤ)) (hj : h 16=some (j.val : ℤ)) (fc : Free c h)
    (fr : Free rows h) (unused : a.ratio=none ∧ a.product=none)
    (gs : ∀ i : Fin d, i.val<n → ∀ r, a.star i r=some (rationalGS a.basis i r))
    (sq : ∀ i : Fin d, i.val<n → a.square i=some (gsSq a.basis i))
    (G : GramWidth a.basis W) (jn : n ≤ j.val) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (nT : n ≤ T) :
    BRow T X L h (Gram.projection c) a.grid
      {a with residual := fun r => some (Gram.projectedPrefix a.basis (col a.basis j) n r)}.grid (projSteps m n W) := by
  let v := col a.basis j
  let state (k : ℕ) : Data m d := {a with residual := fun r => some (Gram.projectedPrefix a.basis v k r)}
  have init := initVectorB E s a j 16 (by decide) hj fr mT (fun r => width_mono (G.basis r j) wd.le)
  have start : BRow T X L h (Gram.initVector 16) a.grid (state 0).grid (loopSteps m 16) := by
    simpa [state,v,col] using init
  suffices loop : BRow T X L h (c.code Gram.correction) (state 0).grid (state n).grid
      (loopSteps n (coefSteps m W+axpySteps m W)) from start.seq loop
  apply counterB c L h (fun k => (state k).grid) n Gram.correction _ len fc.1 fc.2 E.hT nT E.hX
  intro e
  let i : Fin d := e.castLE le
  have lt : i.val<n := e.isLt
  have ij : i.val<j.val := by omega
  have st := s.counter c (by rw [ci]; decide) (by rw [cl]; decide) n e.val
  have E' := E.counter c nT e.isLt.le
  let now := state e.val
  let hh := c.env h n e.val
  have jv : hh 16=some (j.val : ℤ) := by simp [hh,Counter.env,ci,cl,hj]
  have iv : hh 18=some (i.val : ℤ) := by simp [hh,Counter.env,ci,cl,i]
  have free : Free rows hh := by
    obtain ⟨f,g⟩ := fr; simpa [Free,rows,hh,Counter.env,ci,cl] using And.intro f g
  have factor := coefficientB (W := W) E' wd st now j i jv iv (gs i lt) (sq i lt) (fun r => G.basis r j)
    (fun r => G.gs i r) (G.dotv j i ij) (G.sq i) (width_mono (G.ratio j i ij) wd.le) lim
  let q := (v ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i
  let mid := {now with ratio := some q}
  have adjust := axpyB (W := W) E' wd st mid .star i 18 (by decide) iv free mT
    (Gram.projectedPrefix a.basis v e.val) (rationalGS a.basis i) q (fun _ => rfl) (gs i lt) rfl unused.2
    (G.ratio j i ij) (fun r => G.gs i r) (fun r => G.resid j e.val (by omega) r) (fun r => G.prod j i ij r)
    (fun r => by
      have := Gram.projected_succ a.basis v i r
      rw [show e.val=i.val from rfl] at *
      rw [← this]; exact width_mono (G.resid j (i.val+1) (by omega) r) wd.le)
  refine (factor.seq adjust).weaken ?_
  apply Gram.grid_le
  intro k z hz
  cases k <;> simp_all [Data.grid,state,now,mid,q,Gram.projected_succ a.basis v i,show e.val=i.val from rfl]

theorem columnB (E : Env T X L h) (wd : Widths m W X) (s : Static p m d h) (B : Mat m d) (j : Fin d)
    (jv : h 16=some (j.val : ℤ)) (fp : Free prior h) (fr : Free rows h) (G : GramWidth B W)
    (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) :
    BRow T X L h Gram.columnStep (Gram.stage B j.val).grid (Gram.stage B (j.val+1)).grid (columnSteps m d W) := by
  let a := Gram.stage B j.val
  let v := rationalGS B j
  let res := {a with residual := fun r => some (v r)}
  let stars := {res with star := Function.update a.star j (fun r => some (v r))}
  have proj := projectionB (W := W) E wd s a j j.val j.isLt.le prior rfl rfl jv jv fp fr ⟨rfl,rfl⟩
    (by intro i hi r; simp [a,Gram.stage,show i<j from hi]) (by intro i hi; simp [a,Gram.stage,show i<j from hi])
    G le_rfl lim mT (by omega)
  have first : BRow T X L h (Gram.projection prior) a.grid res.grid (projSteps m j.val W) := by
    simpa only [res,v,a,Gram.stage,Gram.projected_column] using proj
  have save := saveVectorB E s res j 16 (by decide) jv fr mT v (fun _ => rfl) (fun r => width_mono (G.gs j r) wd.le)
  have colOK (i : Fin m) : stars.grid (.star i j)=some (v i) := by simp [stars,Data.grid]
  have r1 := gramRoom (T := T) (p := p) (m := m) j.val j.isLt lim
  have norm := dotB (a := stars.grid) (W := W) E 0 s.n (s.starView (hp := hp) (bg := bg) jv) (s.starView jv)
    (s.sqAt jv) v v colOK colOK (fun r => G.gs j r) (fun r => G.gs j r) (by dsimp; omega) (by dsimp; omega) wd.dot
    (by rw [Gram.norm_dot]; exact width_mono (G.sq j) wd.le)
  refine ((first.seq (save.seq norm)).weaken ?_).mono ?_
  · rw [Gram.updateSq]
    apply Gram.grid_le
    intro k q hq
    cases k with
    | basis r i => exact hq
    | residual r | ratio | product => simp [Gram.stage,Data.grid] at hq
    | star r i =>
      by_cases eq : i=j
      · subst i; simpa [Gram.stage,Data.grid,stars,v] using hq
      · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
        simpa [Gram.stage,Data.grid,stars,res,a,eq,(by omega),le_iff_lt_or_eq,ne] using hq
    | square i =>
      by_cases eq : i=j
      · subst i; simpa [Gram.stage,Data.grid,stars,v,Gram.norm_dot] using hq
      · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
        simpa [Gram.stage,Data.grid,stars,res,a,eq,(by omega),le_iff_lt_or_eq,ne] using hq
  · unfold columnSteps projSteps
    have := loopSteps_mono (n := j.val) (n' := d) (S := coefSteps m W+axpySteps m W)
      (S' := coefSteps m W+axpySteps m W) (by omega) le_rfl
    omega

theorem tableB (E : Env T X L h) (wd : Widths m W X) (s : Static p m d h) (B : Mat m d)
    (fc : Free cols h) (fp : Free prior h) (fr : Free rows h) (G : GramWidth B W)
    (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) :
    BRow T X L h Gram.code (Gram.stage B 0).grid (Gram.stage B d).grid (gramSteps m d W) := by
  apply counterB cols L h (fun k => (Gram.stage B k).grid) d Gram.columnStep (columnSteps m d W) s.rank fc.1 fc.2
    E.hT dT E.hX
  intro j
  have st := s.counter cols (by decide) (by decide) d j.val
  have E' := E.counter cols dT j.isLt.le
  exact columnB E' wd st B j (by simp [cols,Counter.env]) (by simpa [Free,prior,cols,Counter.env] using fp)
    (by simpa [Free,rows,cols,Counter.env] using fr) G lim mT dT

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
