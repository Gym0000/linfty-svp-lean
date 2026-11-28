import LinftySVP.Layered.Impl.ReduceBasis.MVWordPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

theorem eval_append (a b : Ops) (m : Memory) : evalBlock (a++b) m=evalBlock b (evalBlock a m) := by
  induction a generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem readPair_aux (dst : R) (m : Memory) (p : ℕ) (q : ℚ) (pd : m 49=(p : ℤ))
    (high : 257<p) (dh : 49<dst.val) (dn : (dst+1).val=dst.val+1)
    (oneVal : m 45=1) (val : Rational.Pair m p q) :
    Rational.Pair (evalBlock (qread dst aux) m) dst.val q := by
  constructor <;> simp (disch := omega) [qread,addr,aux,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    dn,pd,(by omega),oneVal,val.num,val.den,ite_eq_right]

def pairWrites (r : R) := insert r.val (insert (r.val+1) (locals 50))

theorem getQ_path (dst base i : R) (m : Memory) (p j : ℕ) (q : ℚ)
    (dh : 49<dst.val) (dn : (dst+1).val=dst.val+1) (bh : base.val≠49)
    (bp : m base.val=(p : ℤ)) (ix : m i.val=(j : ℤ)) (oneVal : m 45=1)
    (stored : (p=0 ∧ q=0) ∨ (257<p ∧ Rational.Pair m (p+2*j) q)) :
    ∃ v, Physical (getQ dst base i) m v ∧ SameOutside (pairWrites dst) m v ∧ Rational.Pair v dst.val q := by
  rcases stored with ⟨rfl,rfl⟩|⟨ph,lp⟩
  · let os := qset dst 0
    have st := Physical.blockRun os m (by simp [os,qset,Named.Op.lower])
    have fr := evalBlock_frame (d := pairWrites dst) (ops := os) (m := m) (by
      simp [os,qset,writesIn,Op.writeAddress,Named.Op.lower,bank,dn,pairWrites])
    refine ⟨_,Physical.no (by simp [bp]) st,fr.update (by simp [pairWrites,locals]) 1,?_⟩
    constructor <;> simp (disch := omega) [os,qset,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
      dn,show ctl=256 from rfl,ite_eq_right] <;> omega
  · let prefixOps : Ops := [.add aux i i,.add aux base aux]
    let os := prefixOps ++ qread dst aux
    let s := evalBlock prefixOps m
    have st := Physical.blockRun os m (by simp [os,prefixOps,qread,Named.Op.lower])
    have fr := evalBlock_frame (d := pairWrites dst) (ops := os) (m := m) (by
      simp [os,prefixOps,qread,aux,addr,writesIn,Op.writeAddress,Named.Op.lower,bank,dn,pairWrites,locals])
    have ptr : s 49=((p+2*j : ℕ) : ℤ) := by
      simp [s,prefixOps,aux,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,bh,bp,ix]; ring
    have keep := evalBlock_frame (d := ({49} : Finset ℕ)) (ops := prefixOps) (m := m) (by
      simp [prefixOps,aux,writesIn,Op.writeAddress,Named.Op.lower,bank])
    have val : Rational.Pair s (p+2*j) q :=
      ⟨(keep _ (by simp; omega)).trans lp.num,(keep _ (by simp; omega)).trans lp.den⟩
    have read := readPair_aux dst s _ q ptr (by omega) dh dn ((keep 45 (by decide)).trans oneVal) val
    exact ⟨_,Physical.yes (by rw [bp]; exact_mod_cast (show 0<p by omega)) st,fr,by simpa [os,eval_append,s] using read⟩

theorem basisCell_path (dst i j : R) (m : Memory) (p s x y : ℕ) (q : ℚ)
    (dh : 49<dst.val) (dn : (dst+1).val=dst.val+1) (jH : 49<j.val)
    (hp : 257<p) (bp : m basis.val=(p : ℤ)) (st : m stride.val=(s : ℤ))
    (ix : m i.val=(x : ℤ)) (jy : m j.val=(y : ℤ)) (oneVal : m 45=1)
    (stored : Rational.Pair m (p+x*s+2*y) q) :
    ∃ v, Physical (basisCell dst i j) m v ∧ SameOutside (pairWrites dst) m v ∧ Rational.Pair v dst.val q := by
  let os : Ops := [.mul addr i stride,.add aux j j,.add addr basis addr,.add aux addr aux]
  let a := evalBlock os m
  have go := Physical.blockRun (os++qread dst aux) m (by simp [os,qread,Named.Op.lower])
  have fr := evalBlock_frame (d := pairWrites dst) (ops := os++qread dst aux) (m := m) (by
    simp [os,qread,aux,addr,writesIn,Op.writeAddress,Named.Op.lower,bank,dn,pairWrites,locals])
  have ptr : a 49=((p+x*s+2*y : ℕ) : ℤ) := by
    change m 164=(p : ℤ) at bp
    change m 162=(s : ℤ) at st
    simp (disch := omega) [a,os,aux,addr,basis,stride,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,bp,st,ix,jy,ite_eq_right]
    ring
  have keep := evalBlock_frame (d := ({48,49} : Finset ℕ)) (ops := os) (m := m) (by
    simp [os,aux,addr,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have pair : Rational.Pair a (p+x*s+2*y) q :=
    ⟨(keep _ (by simp; omega)).trans stored.num,(keep _ (by simp; omega)).trans stored.den⟩
  have read := readPair_aux dst a _ q ptr (by omega) dh dn ((keep 45 (by decide)).trans oneVal) pair
  exact ⟨_,go,fr,by simpa only [eval_append] using read⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
