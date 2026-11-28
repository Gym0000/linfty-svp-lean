import LinftySVP.Layered.Impl.ReduceBasis.Bezout
import LinftySVP.Layered.Impl.ExactSmall.Row

/-! Publish one rational coordinate as its canonical pair. The common
denominator is positive and the signed row numerator can be zero. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Normalize
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def prepare : Ops := [.add 20 65 74,.add 21 85 74]
def divide : Ops := [.ediv 20 20 33,.ediv 21 21 33]
def storePair : Ops := [.store 83 20,.add 83 83 66,.store 83 21,.add 83 83 66]
def code : Text := .seq (block prepare) (.seq ReduceBasis.Bezout.code (.seq (block divide) (block storePair)))
def regs : Finset ℕ := ReduceBasis.Bezout.writes ∪ {20,21,83}
def writes (p : ℕ) := regs ∪ {p,p+1}

private theorem store_run {w : Window} {m : Memory} {p : ℕ} {x y : ℤ}
    (ptr : m 83 = p) (one : m 66 = 1) (xr : m 20 = x) (yr : m 21 = y)
    (lo : 257 < p) (hi : p+2 ≤ w.hi)
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width) :
    let z := evalBlock storePair m
    Steps w (block storePair) m z 4 ∧ SameOutside (writes p) m z ∧
      z p = x ∧ z (p+1) = y ∧ z 83 = (p+2 : ℕ) := by
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (show p ≤ w.hi by omega)
  have addw : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact addressWidth (show p+1 ≤ w.hi by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w storePair m := by
    simp (disch := omega) [storePair,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,ite_eq_right,operands,memoryAddresses,ptr,one,xr,yr,(by omega)]
    omega
  have touch : writesIn (writes p) storePair m := by
    simp (disch := omega) [writes,regs,storePair,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,
      Finsupp.update_apply,ite_eq_right,ptr,one,(by omega)]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp (disch := omega) [storePair,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    ite_eq_right,ptr,one,xr,yr,(by omega)]
  ring

/-- Registers 65 and 85 contain x and D. Scratch for extended gcd is the
same register bank as C5. The output pointer advances by exactly two. -/
theorem run {w : Window} {m : Memory} (p D K : ℕ) (x : ℤ)
    (ptr : m 83 = p) (xr : m 65 = x) (dr : m 85 = D) (zero : m 74 = 0) (one : m 66 = 1)
    (lo : 257 < p) (hi : p+2 ≤ w.hi) (dpos : 0 < D) (dx : D ≤ K) (bx : x.natAbs ≤ K)
    (kw : K.size ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 30+30*x.natAbs.size ∧ SameOutside (writes p) m u ∧
      u p = (mkRat x D).num ∧ u (p+1) = ((mkRat x D).den : ℤ) ∧ u 83 = (p+2 : ℕ) := by
  have wx : bits x ≤ (w.env 0).width := (Nat.size_le_size bx).trans kw
  have wd : addressBits D ≤ (w.env 0).width := (Nat.size_le_size dx).trans kw
  have safe : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,zero,xr,dr,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {20,21} prepare m := by simp [prepare,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let v := evalBlock prepare m
  have keep : SameOutside {20,21} m v := evalBlock_frame touch
  have words : v 20 = x ∧ v 21 = (D : ℤ) := by
    simp [v,evalBlock,prepare,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xr,dr,zero]
  obtain ⟨t,i,gcdRun,ic,frame,g,_,_,_,_⟩ := ReduceBasis.Bezout.run x D K words.1 words.2 bx
    (by simpa using dx) (by omega) (by omega) kw
  let G := D.gcd x.natAbs
  have gd : Int.gcd x (D : ℤ) = G := by simp [G,Int.gcd_eq_natAbs_gcd_natAbs,Nat.gcd_comm]
  rw [gd] at g
  have gw : addressBits G ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.gcd_le_left _ dpos)).trans wd
  have tx := (frame 20 (by decide)).trans words.1
  have td := (frame 21 (by decide)).trans words.2
  have safeD : safeBlock w divide t := by
    simp [divide,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,g,tx,td]; omega
  have touchD : writesIn {20,21} divide t := by simp [divide,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let y := evalBlock divide t
  have divFrame : SameOutside {20,21} t y := evalBlock_frame touchD
  have vals : y 20 = x/(G : ℤ) ∧ y 21 = ((D/G : ℕ) : ℤ) := by
    simp [y,evalBlock,divide,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tx,td,g,Int.natCast_ediv]
  have pr := (divFrame 83 (by decide)).trans ((frame 83 (by decide)).trans ((keep 83 (by decide)).trans ptr))
  have o := (divFrame 66 (by decide)).trans ((frame 66 (by decide)).trans ((keep 66 (by decide)).trans one))
  obtain ⟨store,wrote,px,py,pend⟩ := store_run pr o vals.1 vals.2 lo hi
    ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans wx) ((Nat.size_le_size (Nat.div_le_self D G)).trans wd)
  have wr : SameOutside regs m y := (keep.mono (by decide)).trans
    ((frame.mono (by decide)).trans (divFrame.mono (by decide)))
  refine ⟨_,_,(Steps.block _ safe).seq (gcdRun.seq ((Steps.block _ safeD).seq store)),by
    change 2+(i+(2+4)) ≤ _; omega,(wr.mono Finset.subset_union_left).trans wrote,?_,?_,pend⟩
  · simpa only [Rat.num_mkRat,ite_eq_right dpos.ne',G] using px
  · simpa only [Rat.den_mkRat,ite_eq_right dpos.ne',G] using py

end LinftySVP.Layered.Main.Impl.ExactSmall.Normalize
