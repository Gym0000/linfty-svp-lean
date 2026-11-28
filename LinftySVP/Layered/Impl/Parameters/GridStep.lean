import LinftySVP.Layered.Impl.Parameters.GridCode
import LinftySVP.Layered.Impl.Parameters.ScaleBounds
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! One physical emission. All comparisons use integer cross-products and the
loop guard accepts equality. The successor is reduced with the published gcd
program before it becomes the next candidate. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Grid
open Algorithm Structured Model Kit ReduceBasis
open Implementation.ClosureScaleGridMath

def guardValue (x upper : ℚ) : ℤ := upper.num*x.den - x.num*upper.den+1

theorem guard_pos (x upper : ℚ) : 0 < guardValue x upper ↔ x ≤ upper := by
  rw [Rat.le_iff]
  unfold guardValue
  omega

structure Cursor (a : Input) (j p : ℕ) (m : Memory) : Prop where
  current : Rational.Pair m 200 (scaleAt a.B j)
  upper : Rational.Pair m 202 (scaleUpper a.B a.valid.1 : ℚ)
  factorNum : m 204 = ((a.n^3+1 : ℕ) : ℤ)
  factorDen : m 205 = ((a.n^3 : ℕ) : ℤ)
  dest : m 206 = p
  length : m 207 = j
  one : m 208 = 1
  zero : m 209 = 0

def bankWrites : Finset ℕ := Normalize.writes ∪ {200,201,206,207,210,211,ctl}
def changes (p len : ℕ) := bankWrites ∪ Finset.Ico p (p+2*len)

theorem cursor_keep {a j p m u} (c : Cursor a j p m) {s : Finset ℕ}
    (f : SameOutside s m u) (disjoint : ∀ i, 200 ≤ i → i ≤ 209 → i ∉ s) : Cursor a j p u := by
  have keep (i : ℕ) (l : 200 ≤ i) (h : i ≤ 209) := f i (disjoint i l h)
  exact ⟨⟨(keep 200 (by decide) (by decide)).trans c.current.num,
    (keep 201 (by decide) (by decide)).trans c.current.den⟩,
    ⟨(keep 202 (by decide) (by decide)).trans c.upper.num,
    (keep 203 (by decide) (by decide)).trans c.upper.den⟩,
    (keep 204 (by decide) (by decide)).trans c.factorNum,(keep 205 (by decide) (by decide)).trans c.factorDen,
    (keep 206 (by decide) (by decide)).trans c.dest,(keep 207 (by decide) (by decide)).trans c.length,
    (keep 208 (by decide) (by decide)).trans c.one,(keep 209 (by decide) (by decide)).trans c.zero⟩

set_option backward.isDefEq.respectTransparency true

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "grid_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    compare,emit,advance,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false,ite_eq_right,ite_eq_left,add_zero, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | (intro d h; cases h) | omega | skip)

attribute [local irreducible] scaleAt scaleUpper ceilingWidth count

theorem compare_path {a j p m} (c : Cursor a j p m) {w : Window} (le : j ≤ count a)
    (fit : stdWidth a ≤ w.width) (room : 256 < w.hi) :
    let u := evalBlock compare m
    Steps w (block compare) m u 4 ∧ SameOutside ({210,211} : Finset ℕ) m u ∧
      u 210 = guardValue (scaleAt a.B j) (scaleUpper a.B a.valid.1 : ℚ) ∧
      bits (u 210) ≤ (w.env 0).width := by
  let x := scaleAt a.B j
  let y : ℚ := scaleUpper a.B a.valid.1
  let B := ceilingWidth a
  have wx := scaleWidth a le
  have wy := upperWidth a
  have wide := width_fits a fit
  have fy := factorsWidth a
  have xn : m 200 = x.num := c.current.num
  have xd : m 201 = (x.den : ℤ) := c.current.den
  have yn : m 202 = y.num := c.upper.num
  have yd : m 203 = (y.den : ℤ) := c.upper.den
  have one := c.one
  have wxN : bits x.num ≤ B := wx.num
  have wxD : bits (x.den : ℤ) ≤ B := wx.den
  have wyN : bits y.num ≤ B := wy.num.trans fy.2.2
  have wyD : bits (y.den : ℤ) ≤ B := wy.den.trans fy.2.2
  have ba : bits (y.num*x.den) ≤ 2*B := (Random.bits_mul_le ..).trans (by omega)
  have bb : bits (x.num*y.den) ≤ 2*B := (Random.bits_mul_le ..).trans (by omega)
  have bc := Random.bits_sub_le _ _ ba bb
  have b1 : bits (1 : ℤ) ≤ 2*B+1 := by change 1 ≤ _; omega
  have bg := Random.bits_add_le _ (1 : ℤ) bc b1
  change 2*B+3 ≤ _ at wide
  have val : evalBlock compare m 210 = guardValue x y := by unfold guardValue; grid_eval
  have safe : safeBlock w compare m := by
    clear c fit le fy
    grid_eval
  exact ⟨Steps.block compare safe,evalBlock_frame (ops := compare) (by grid_eval),val,
    val ▸ bg.trans (by omega)⟩

private def emitWrites (p : ℕ) : Finset ℕ := {20,21,206,207,p,p+1}

private theorem emit_path {a j p m} (c : Cursor a j p m) {w : Window} (lo : 257 < p)
    (hi : p+2 ≤ w.hi) (le : j ≤ count a) (jp : j ≤ p) (fit : stdWidth a ≤ w.width) :
    let u := evalBlock emit m
    let x := scaleAt a.B j
    Steps w (block emit) m u 7 ∧ SameOutside (emitWrites p) m u ∧
      u p = x.num ∧ u (p+1) = (x.den : ℤ) ∧ u 206 = (p+2 : ℕ) ∧ u 207 = (j+1 : ℕ) ∧
      u 20 = x.num*((a.n^3+1 : ℕ) : ℤ) ∧ u 21 = (x.den : ℤ)*(a.n^3 : ℕ) := by
  let x := scaleAt a.B j
  have xn : m 200 = x.num := c.current.num
  have xd : m 201 = (x.den : ℤ) := c.current.den
  have ptr := c.dest; have len := c.length; have one := c.one
  have fn := c.factorNum; have fd := c.factorDen
  have ws := scaleWidth a le; have factors := factorsWidth a; have wide := width_fits a fit
  have wn : bits x.num ≤ (w.env 0).width := ws.num.trans (by omega)
  have wd : bits (x.den : ℤ) ≤ (w.env 0).width := ws.den.trans (by omega)
  have wfn := factors.1.trans (by omega : ceilingWidth a ≤ (w.env 0).width)
  have wfd := factors.2.1.trans (by omega : ceilingWidth a ≤ (w.env 0).width)
  have lit : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wp := addressWidth (w := w) (x := p) (by omega)
  have wp1 := addressWidth (w := w) (x := p+1) (by omega)
  have wj := addressWidth (w := w) (x := j) (by omega)
  dsimp only
  have safe : safeBlock w emit m := by
    clear c ws factors wide fit le jp
    grid_eval
  refine ⟨Steps.block emit safe,evalBlock_frame (ops := emit) (by unfold emitWrites; grid_eval),?_⟩
  grid_eval

theorem successor_ratio (a : Input) (j : ℕ) :
    let x := scaleAt a.B j
    ((x.num*((a.n^3+1 : ℕ) : ℤ) : ℤ) : ℚ) / ((x.den : ℤ)*(a.n^3 : ℕ) : ℤ) = scaleAt a.B (j+1) := by
  dsimp only
  rw [scaleAt_succ,ratio_eq a.valid.1]
  push_cast
  rw [mul_div_mul_comm,Rat.num_div_den]
  ring

private theorem finish_path {w : Window} {m : Memory} (x : ℚ) (val : Rational.Pair m 10 x)
    (z : m 209 = 0) {B : ℕ} (width : Rational.Width x B) (fit : B ≤ (w.env 0).width) (room : 256 < w.hi) :
    let u := evalBlock advance m
    Steps w (block advance) m u 2 ∧ SameOutside ({200,201} : Finset ℕ) m u ∧ Rational.Pair u 200 x := by
  have n := val.num
  have d : m 11 = (x.den : ℤ) := val.den
  have v := width.num.trans fit
  have v' := width.den.trans fit
  have zero : bits (0 : ℤ) = 0 := rfl
  exact ⟨Steps.block _ (by grid_eval),evalBlock_frame (by grid_eval),⟨by grid_eval,by grid_eval⟩⟩

def stepFuel (a : Input) := 50+60*ceilingWidth a

theorem step {a j p m} (c : Cursor a j p m) {w : Window} (lo : 257 < p)
    (hi : p+2 ≤ w.hi) (le : j < count a) (jp : j ≤ p) (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w body m u k ∧ k ≤ stepFuel a ∧ SameOutside (changes p 1) m u ∧
      Cursor a (j+1) (p+2) u ∧ u 210 = guardValue (scaleAt a.B (j+1)) (scaleUpper a.B a.valid.1 : ℚ) ∧
      bits (u 210) ≤ (w.env 0).width ∧ u p = (scaleAt a.B j).num ∧ u (p+1) = ((scaleAt a.B j).den : ℤ) := by
  let x := scaleAt a.B j
  let y := scaleAt a.B (j+1)
  let B := ceilingWidth a
  have ws := scaleWidth a le.le
  have fs := factorsWidth a
  have wide := width_fits a fit
  let s := evalBlock emit m
  obtain ⟨er,ef,pn,pd,dest,len,rawN,rawD⟩ := emit_path c lo hi le.le jp fit
  have prod := (Random.bits_mul_le x.num ((a.n^3+1 : ℕ) : ℤ)).trans (Nat.add_le_add ws.num fs.1)
  have den := (Random.bits_mul_le (x.den : ℤ) ((a.n^3 : ℕ) : ℤ)).trans (Nat.add_le_add ws.den fs.2.1)
  have pos : 1 ≤ B := by have := fs.2.2; have sd := Preprocessing.Encoding.basis_dim_le_size a.B; have := a.valid.1; change a.n ≤ a.S at sd; omega
  have room : 256 < w.hi := by omega
  obtain ⟨v,k,norm,kb,nf,nn,nd,_,_⟩ := Normalize.run _ _ rawN rawD (2*B) (by simpa only [two_mul] using prod)
    (by simpa only [two_mul] using den) (by omega) room (by change 2*ceilingWidth a ≤ _; omega)
  rw [successor_ratio] at nn nd
  have stable (r : ℕ) (l : r < 258) (exc : r ∉ Normalize.writes) (e : r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 206 ∧ r ≠ 207) :
      v r = m r := (nf r exc).trans (ef r (by simp [emitWrites,e.1,e.2.1,e.2.2.1,e.2.2.2]; omega))
  obtain ⟨ar,af,cur⟩ := finish_path y ⟨nn,nd⟩ ((stable 209 (by decide) (by decide) (by decide)).trans c.zero)
    (scaleWidth a le) (by omega) room
  let t := evalBlock advance v
  have keep (r : ℕ) (high : 202 ≤ r) (low : r ≤ 209) : t r = s r := by
    apply (af r (by simp; omega)).trans (nf r ?_)
    exact fun h => by have := (by decide : Disjoint Normalize.writes (Finset.Icc 202 209)); exact Finset.disjoint_left.mp this h (Finset.mem_Icc.mpr ⟨high,low⟩)
  have fixed (r : ℕ) (h : 202 ≤ r) (i : r ≤ 209) (ex : r ≠ 206 ∧ r ≠ 207) : t r = m r :=
    (keep r h i).trans (ef r (by simp [emitWrites]; omega))
  have start : Cursor a (j+1) (p+2) t :=
    ⟨cur,⟨(fixed 202 (by decide) (by decide) (by decide)).trans c.upper.num,
      (fixed 203 (by decide) (by decide) (by decide)).trans c.upper.den⟩,
      (fixed 204 (by decide) (by decide) (by decide)).trans c.factorNum,
      (fixed 205 (by decide) (by decide) (by decide)).trans c.factorDen,
      (keep 206 (by decide) (by decide)).trans dest,(keep 207 (by decide) (by decide)).trans len,
      (fixed 208 (by decide) (by decide) (by decide)).trans c.one,(fixed 209 (by decide) (by decide) (by decide)).trans c.zero⟩
  obtain ⟨cr,cf,g,gw⟩ := compare_path start le fit room
  have result := cursor_keep start cf (by intro i h1 h2; simp; omega)
  have endF : SameOutside bankWrites s (evalBlock compare t) :=
    ((nf.mono Finset.subset_union_left).trans (af.mono (by decide))).trans (cf.mono (by decide))
  have after (i : ℕ) (hi : 257 < i) : evalBlock compare t i = s i := endF i
    (fun h => by have := Finset.mem_range.mp ((by decide : bankWrites ⊆ Finset.range 258) h); omega)
  refine ⟨_,_,er.seq (norm.seq (ar.seq cr)),?_,(ef.mono ?_).trans (endF.mono Finset.subset_union_left),
    result,g,gw,(after p lo).trans pn,(after (p+1) (by omega)).trans pd⟩
  · change 7+(k+(2+4)) ≤ 50+60*B; omega
  · intro i h
    simp only [emitWrites,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

end LinftySVP.Layered.Main.Impl.Parameters.Grid
