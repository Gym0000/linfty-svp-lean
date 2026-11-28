import LinftySVP.Layered.Impl.Terminal.Packet
import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! Compute a report's canonical rational coordinates directly from the
two immutable occurrence rows. The destination is a separate packet slice. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Difference
open Algorithm Structured Model Kit ReduceBasis

def loadOps : Ops :=
  [.load 10 100,.add 105 100 104,.load 11 105,.load 12 101,.add 105 101 104,.load 13 105]
def putOps : Ops :=
  [.store 102 10,.add 105 102 104,.store 105 11,.add 100 100 106,.add 101 101 106,
   .add 102 102 106,.sub 103 103 104]
def body : Text := .seq (block loadOps) (.seq (Rational.code .sub) (block putOps))
def code : Text := .whilePos 103 body

def scratch : Finset ℕ := {10,11,12,13,100,101,102,103,105,ctl} ∪ Normalize.writes
def writes (dst count : ℕ) := scratch ∪ Finset.Ico dst (dst+2*count)

structure Cursor (m : Memory) (p q dst left : ℕ) : Prop where
  x : m 100 = p
  y : m 101 = q
  target : m 102 = dst
  count : m 103 = left
  one : m 104 = 1
  two : m 106 = 2

theorem scratch_high {i : ℕ} (h : 256 < i) : i ∉ scratch := by
  simp [scratch,Normalize.writes,Bezout.writes,show ctl = 256 by rfl]
  omega

private def loadRegs : Finset ℕ := {10,11,12,13,105}
private def putWrites (dst : ℕ) : Finset ℕ := {100,101,102,103,105,dst,dst+1}

private theorem load_path {w : Window} {m : Memory} {p q dst left b : ℕ} {x y : ℚ}
    (cur : Cursor m p q dst left) (rx : Rational.Pair m p x) (ry : Rational.Pair m q y)
    (lo : 257 < p ∧ 257 < q) (cap : p+1 < w.hi ∧ q+1 < w.hi)
    (wx : Rational.Width x b) (wy : Rational.Width y b) (word : b ≤ (w.env 0).width) :
    let u := evalBlock loadOps m
    Steps w (block loadOps) m u 6 ∧ SameOutside loadRegs m u ∧ Rational.Pair u 10 x ∧
      Rational.Pair u 12 y := by
  obtain ⟨hp,hq⟩ := lo
  obtain ⟨pn,qd,_,_,one,_⟩ := cur
  obtain ⟨a,ad⟩ := rx
  obtain ⟨b',bd⟩ := ry
  obtain ⟨xn,xd⟩ := wx
  obtain ⟨yn,yd⟩ := wy
  change addressBits x.den ≤ b at xd
  change addressBits y.den ≤ b at yd
  have pointer {t : ℕ} (h : t+1 < w.hi) : bits ((t : ℤ)+1) ≤ (w.env 0).width := by
    simpa using addressWidth (w := w) h.le
  have wp : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have wq : addressBits q ≤ (w.env 0).width := addressWidth (by omega)
  have pp := pointer cap.1
  have qp := pointer cap.2
  have lit : bits 1 ≤ (w.env 0).width := addressWidth (w := w) (show 1 ≤ w.hi by omega)
  have qi : ((q : ℤ)+1).toNat = q+1 := by omega
  have safe : safeBlock w loadOps m := by
    simp (disch := omega) [loadOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,pn,qd,one,(by omega),qi,a,ad,b',bd]
    omega
  have touch : writesIn loadRegs loadOps m := by simp [loadOps,loadRegs,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;>
    constructor <;> simp (disch := omega) [loadOps,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ite_eq_right,pn,qd,one,(by omega),qi,a,ad,b',bd]

private theorem put_path {w : Window} {m : Memory} {p q dst left : ℕ} {z : ℚ}
    (cur : Cursor m p q dst (left+1)) (val : Rational.Pair m 10 z) (lo : 257 < dst)
    (cap : p+2 ≤ w.hi ∧ q+2 ≤ w.hi ∧ dst+2 ≤ w.hi ∧ left+1 ≤ w.hi)
    (word : Rational.Width z (w.env 0).width) :
    let u := evalBlock putOps m
    Steps w (block putOps) m u 7 ∧ SameOutside (putWrites dst) m u ∧
      Rational.Pair u dst z ∧ Cursor u (p+2) (q+2) (dst+2) left := by
  obtain ⟨xp,yp,dp,lp,one,two⟩ := cur
  obtain ⟨vn,vd⟩ := val
  change m 11 = (z.den : ℤ) at vd
  obtain ⟨nw,dw⟩ := word
  change addressBits z.den ≤ _ at dw
  have ptr (i : ℕ) (hi : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := addressWidth hi
  have pw := ptr p (by omega)
  have qw := ptr q (by omega)
  have dd := ptr dst (by omega)
  have dl : bits ((dst : ℤ)+1) ≤ (w.env 0).width := by simpa using addressWidth (w := w) (x := dst+1) (by omega)
  have lw : bits ((left : ℤ)+1) ≤ (w.env 0).width := by simpa using addressWidth (w := w) (x := left+1) (by omega)
  have oi : bits (1 : ℤ) ≤ (w.env 0).width := ptr 1 (by omega)
  have ti : bits (2 : ℤ) ≤ (w.env 0).width := ptr 2 (by omega)
  have next : ((dst : ℤ)+1).toNat = dst+1 := by omega
  have safe : safeBlock w putOps m := by
    simp (disch := omega) [putOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,ite_eq_right,memoryAddresses,operands,xp,yp,dp,lp,one,two,vn,vd,next]
    omega
  have touch : writesIn (putWrites dst) putOps m := by
    simp (disch := omega) [putOps,putWrites,writesIn,Named.Op.lower,bank,Op.writeAddress,
      Op.eval,Finsupp.update_apply,ite_eq_right,dp,one,next]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;>
    constructor <;> simp (disch := omega) [putOps,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ite_eq_right,xp,yp,dp,lp,one,two,vn,vd,next]

theorem cell_path {w : Window} {m : Memory} {p q dst left b : ℕ} {x y : ℚ}
    (cur : Cursor m p q dst (left+1)) (rx : Rational.Pair m p x) (ry : Rational.Pair m q y)
    (lo : 257 < p ∧ 257 < q ∧ 257 < dst)
    (cap : p+2 ≤ w.hi ∧ q+2 ≤ w.hi ∧ dst+2 ≤ w.hi ∧ left+1 ≤ w.hi)
    (wx : Rational.Width x b) (wy : Rational.Width y b) (word : 2*b+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w body m u k ∧ k ≤ 81+60*b ∧ SameOutside (writes dst 1) m u ∧
      Rational.Pair u dst (x-y) ∧ Cursor u (p+2) (q+2) (dst+2) left := by
  obtain ⟨load,f,xx,yy⟩ := load_path (w := w) cur rx ry ⟨lo.1,lo.2.1⟩ (by omega) wx wy (by omega)
  obtain ⟨v,k,sub,charge,g,r,diff⟩ := Rational.run .sub x y b xx yy wx wy (by omega) word
  have keep : SameOutside (loadRegs ∪ Normalize.writes) m v := f.union_trans g
  have unchanged : Cursor v p q dst (left+1) := by
    obtain ⟨xp,yp,dp,lp,one,two⟩ := cur
    exact ⟨(keep 100 (by decide)).trans xp,(keep 101 (by decide)).trans yp,
      (keep 102 (by decide)).trans dp,(keep 103 (by decide)).trans lp,
      (keep 104 (by decide)).trans one,(keep 106 (by decide)).trans two⟩
  obtain ⟨put,h,out,next⟩ := put_path (w := w) unchanged r lo.2.2 cap ⟨diff.num.trans word,diff.den.trans word⟩
  have inc : loadRegs ∪ Normalize.writes ⊆ scratch := by decide
  have final : putWrites dst ⊆ writes dst 1 := by
    intro i hi
    simp [putWrites] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Finset.mem_union_left _ (by decide) |
      apply Finset.mem_union_right; simp [Finset.mem_Ico]
  exact ⟨_,6+(k+7),load.seq (sub.seq put),by omega,(keep.mono (inc.trans Finset.subset_union_left)).trans
    (h.mono final),out,next⟩

end LinftySVP.Layered.Main.Impl.Terminal.Difference
