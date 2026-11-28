import LinftySVP.Layered.Impl.Leaf.Geometry
import LinftySVP.Layered.Impl.Leaf.Model

/-! Evaluate and publish one projected coordinate using a row of the basis
and the retained vector of integer coefficients. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Projection

open Algorithm Structured Model Kit ReduceBasis

private def loadOps : Ops := [.const 147 1,.add 148 145 147,.load 12 145,.load 13 148]
private def storeOps : Ops := [.const 147 1,.add 148 146 147,.store 146 10,.store 148 11]

def code : Text := .seq DotProduct.code (.seq (block loadOps)
  (.seq (Rational.code .add) (.seq Geometry.faceCode (block storeOps))))

def loadWrites : Finset ℕ := {12,13,147,148}
def storeWrites (dst : ℕ) : Finset ℕ := {147,148,dst,dst+1}
def writes (dst : ℕ) : Finset ℕ :=
  DotProduct.writes ∪ loadWrites ∪ Normalize.writes ∪ Geometry.faceWrites ∪ storeWrites dst

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "row_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    loadOps,storeOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem load_path {w : Window} {m : Memory} {p B : ℕ} {c : ℚ}
    (ptr : m 145 = p) (read : Rational.Pair m p c) (word : Rational.Width c B)
    (high : 257 < p) (room : p+1 < w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock loadOps m
    Steps w (block loadOps) m u 4 ∧ SameOutside loadWrites m u ∧ Rational.Pair u 12 c := by
  have pi : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have pw := address_word (w := w) (addr := p) (by omega)
  have pws := address_word room.le
  have out (i : ℕ) (hi : i < 258) : p ≠ i := by omega
  obtain ⟨num,den⟩ := read
  obtain ⟨wn,wd⟩ := word
  refine ⟨Steps.block _ (by row_eval),evalBlock_frame (by unfold loadWrites; row_eval),⟨?_,?_⟩⟩ <;>
    row_eval

private theorem store_path {w : Window} {m : Memory} {p B : ℕ} {x : ℚ}
    (ptr : m 146 = p) (value : Rational.Pair m 10 x) (word : Rational.Width x B)
    (above : 257 < p) (room : p+1 < w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock storeOps m
    Steps w (block storeOps) m u 4 ∧ SameOutside (storeWrites p) m u ∧ Rational.Pair u p x := by
  have pi : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have pw := address_word (w := w) (addr := p) (by omega)
  have pws := address_word room.le
  have out (i : ℕ) (hi : i < 258) : p ≠ i := by omega
  have notAt (i : ℕ) (hi : i < 258) : i ≠ p := by omega
  have outs (i : ℕ) (hi : i < 258) : p+1 ≠ i := by omega
  have ins (i : ℕ) (hi : i < 258) : i ≠ p+1 := by omega
  obtain ⟨num,den⟩ := value
  change m 11 = _ at den
  obtain ⟨wn,wd⟩ := word
  refine ⟨Steps.block _ (by row_eval),evalBlock_frame (by unfold storeWrites; row_eval <;> tauto),⟨?_,?_⟩⟩ <;>
    row_eval

private theorem wmono {q : ℚ} {A B : ℕ} (h : Rational.Width q A) (le : A ≤ B) : Rational.Width q B :=
  ⟨h.num.trans le,h.den.trans le⟩

private theorem keep_pair {m u : Memory} {d : Finset ℕ} {p : ℕ} {x : ℚ}
    (frame : SameOutside d m u) (a : p ∉ d) (b : p+1 ∉ d) (h : Rational.Pair m p x) :
    Rational.Pair u p x :=
  ⟨(frame _ a).trans h.num,(frame _ b).trans h.den⟩

/-- One complete coordinate after the inverse pass. The offset and pair
addresses are the actual two indirect loads and stores. -/
theorem path {w : Window} {m : Memory} {n B p dst : ℕ} (x y : DotProduct.View)
    (row coeff : Vec n) (offset radius : ℚ)
    (xf : x.fits w n) (yf : y.fits w n) (rank : m 94 = n) (header : DotProduct.Header m x y)
    (xs : x.stores m row) (ys : y.stores m coeff)
    (rx : ∀ i, Rational.Width (row i) B) (ry : ∀ i, Rational.Width (coeff i) B)
    (off : m 145 = p) (atDst : m 146 = dst) (offData : Rational.Pair m p offset)
    (rd : Rational.Pair m 57 radius) (wo : Rational.Width offset B) (wr : Rational.Width radius B)
    (above : 257 < p) (high : p+1 < w.hi) (dAbove : 257 < dst) (dHigh : dst+1 < w.hi)
    (dim : n ≤ w.hi) (room : ctl < w.hi) :
    let D := 1+n*(2*B+1)
    let E := B+D
    4*E+4 ≤ (w.env 0).width →
    let q := row ⬝ᵥ coeff + offset
    ∃ u k, Steps w code m u k ∧ k ≤ 132+20*n+30*D+60*E ∧ SameOutside (writes dst) m u ∧
      Rational.Pair u dst q ∧ Rational.Width q (2*E+1) ∧
      (u 62 = 1 ↔ -radius ≤ q ∧ q < radius) ∧ (u 62 = 0 ∨ u 62 = 1) := by
  dsimp only
  let D := 1+n*(2*B+1)
  let E := B+D
  intro fit
  have fit' : 4*E+4 ≤ (w.env 0).width := fit
  have outside (d : Finset ℕ) (h : ∀ i ∈ d, i < 258) : p ∉ d ∧ p+1 ∉ d :=
    ⟨fun a => by have := h p a; omega,fun a => by have := h (p+1) a; omega⟩
  have inBank : ∀ i ∈ DotProduct.writes, i < 258 := by
    intro i h
    simp [DotProduct.writes,DotProduct.loopWrites,Normalize.writes,Bezout.writes,show ctl = 256 from rfl] at h
    omega
  obtain ⟨a,k,dot,dk,df,dp,dw⟩ := DotProduct.run x y row coeff xf yf rank header xs ys rx ry dim room (by omega)
  obtain ⟨lo,hi⟩ := outside _ inBank
  obtain ⟨load,lf,lp⟩ := load_path ((df 145 (by decide)).trans off) (keep_pair df lo hi offData)
    wo above high (by omega)
  obtain ⟨b,l,add,al,af,ap,aw⟩ := Rational.run .add _ _ E (keep_pair lf (by decide) (by decide) dp) lp
    (wmono dw (by dsimp [E,D]; omega)) (wmono wo (by dsimp [E,D]; omega)) room (by omega)
  have first : SameOutside (DotProduct.writes ∪ loadWrites ∪ Normalize.writes) m b :=
    (df.union_trans lf).union_trans af
  have rad := keep_pair first (by decide) (by decide) rd
  have wr' : Rational.Width radius (2*E+1) := wmono wr (by dsimp [E,D]; omega)
  obtain ⟨v,i,test,ic,tf,inside,flag⟩ := Geometry.face_path ap rad aw wr' room (by omega)
  have all := first.union_trans tf
  have ptr := (all 146 (by decide)).trans atDst
  obtain ⟨store,sf,out⟩ := store_path ptr (keep_pair tf (by decide) (by decide) ap) aw dAbove dHigh (by omega)
  have stay : 62 ∉ storeWrites dst := by
    simp [storeWrites]; omega
  refine ⟨_,k+(4+(l+(i+4))),dot.seq (load.seq (add.seq (test.seq store))),?_,all.union_trans sf,
    out,aw,?_,?_⟩
  · change _ ≤ 132+20*n+30*D+60*E
    change k ≤ 41+20*n+30*D at dk
    omega
  · rw [sf 62 stay]
    exact inside
  · rw [sf 62 stay]
    exact flag

def coefficients {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) : Vec n :=
  fun i => ⌊(rationalInverse d.gamma.basis).mulVec (Leaf.offset d rank-c) i⌋

theorem point_row {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) (j : Fin n) :
    d.gamma.basis j ⬝ᵥ coefficients d c rank + c j = point d c rank j := by
  rw [point_eq]
  exact add_comm _ _

end LinftySVP.Layered.Main.Impl.Leaf.Projection
