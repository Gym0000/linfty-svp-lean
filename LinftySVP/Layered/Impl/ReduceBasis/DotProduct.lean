import LinftySVP.Layered.Impl.ReduceBasis.Rational

/-! Strided, rational dot product for GS and Voronoi scores. The running
numerator/denominator need not be coprime. Both have a linear bit bound in
the number of visited entries and are normalized once at return. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.DotProduct
open Algorithm Structured Kit

structure View where
  base : ℕ
  stride : ℕ

def View.atIndex (v : View) (i : ℕ) := v.base + i*v.stride
def View.fits (v : View) (w : Window) (n : ℕ) := 257 < v.base ∧ v.stride ≤ w.hi ∧
  ∀ i : Fin n, v.atIndex i.val + 1 < w.hi

def View.stores {n} (v : View) (m : Memory) (x : Fin n → ℚ) :=
  ∀ i, Rational.Pair m (v.atIndex i.val) (x i)

private def setup : Ops := [.const 20 0,.const 21 1,.add 95 94 20,.const 96 1]
private def fetch : Ops := [.sub 95 95 96,
  .mul 97 95 91,.add 97 90 97,.load 98 97,.add 97 97 96,.load 99 97,
  .mul 100 95 93,.add 100 92 100,.load 101 100,.add 100 100 96,.load 102 100]
private def addTerm : Ops := [.mul 103 98 101,.mul 104 99 102,.mul 20 20 104,
  .mul 103 103 21,.add 20 20 103,.mul 21 21 104]
private def body := (Named.Stmt.seq (block fetch) (block addTerm) : Text)
private def loopCode : Text := .whilePos 95 body
def code : Text := .seq (block setup) (.seq loopCode Normalize.code)
def loopWrites : Finset ℕ := {ctl,20,21} ∪ Finset.Icc 95 104
def writes : Finset ℕ := loopWrites ∪ Normalize.writes

structure Header (m : Memory) (x y : View) : Prop where
  xBase : m 90=x.base
  xStride : m 91=x.stride
  yBase : m 92=y.base
  yStride : m 93=y.stride

private theorem setupPath {w : Window} {n : ℕ} {m : Memory} (rank : m 94=n)
    (size : n≤w.hi) (room : 256<w.hi) :
    let t := evalBlock setup m
    Steps w (block setup) m t 4 ∧ SameOutside loopWrites m t ∧
      t 20=0 ∧ t 21=1 ∧ t 95=n ∧ t 96=1 := by
  have zero : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have one : bits (1:ℤ)≤(w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have nw : addressBits n≤(w.env 0).width := addressWidth size
  have safe : safeBlock w setup m := by
    simp [setup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,rank]; omega
  have touched : writesIn loopWrites setup m := by simp [setup,writesIn,Op.writeAddress,Named.Op.lower,bank,loopWrites]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rank]

private theorem pointerWidth (v : View) (w : Window) (n : ℕ) (cap : v.atIndex n + 1 < w.hi) :
    addressBits v.base ≤ (w.env 0).width ∧ bits ((n : ℤ)*v.stride) ≤ (w.env 0).width ∧
    bits ((v.base : ℤ)+n*v.stride) ≤ (w.env 0).width ∧
    bits ((v.base : ℤ)+n*v.stride+1) ≤ (w.env 0).width := by
  unfold View.atIndex at cap
  refine ⟨addressWidth (by omega),?_,?_,?_⟩
  · simpa only [Nat.cast_mul] using (addressWidth (w := w) (x := n*v.stride) (by omega))
  · simpa only [Nat.cast_add,Nat.cast_mul] using (addressWidth (w := w) (x := v.base+n*v.stride) (by omega))
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using addressWidth cap.le

private theorem pointers (v : View) (n : ℕ) :
    ((v.base : ℤ)+n*v.stride).toNat=v.atIndex n ∧
    ((v.base : ℤ)+n*v.stride+1).toNat=v.atIndex n+1 := by
  simp only [View.atIndex,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast,
    show (1:ℤ)=(1:ℕ) from rfl,true_and]

set_option maxHeartbeats 1200000 in
private theorem fetchPath {w : Window} {x y : View} {n B : ℕ} {m : Memory} {a b : ℚ}
    (h : Header m x y) (left : m 95=(n+1 : ℕ)) (one : m 96=1)
    (ax : Rational.Pair m (x.atIndex n) a) (by' : Rational.Pair m (y.atIndex n) b)
    (hx : 257 < x.base) (hy : 257 < y.base) (size : n+1≤w.hi)
    (sx : x.stride≤w.hi) (sy : y.stride≤w.hi) (roomX : x.atIndex n+1<w.hi) (roomY : y.atIndex n+1<w.hi)
    (wa : Rational.Width a B) (wb : Rational.Width b B) (wide : B≤(w.env 0).width) :
    let t := evalBlock fetch m
    Steps w (block fetch) m t 11 ∧ SameOutside (Finset.Icc 95 102) m t ∧
      t 95=n ∧ Rational.Pair t 98 a ∧ Rational.Pair t 101 b := by
  obtain ⟨px,mx,axw,adx⟩ := pointerWidth x w n roomX
  obtain ⟨py,my,byw,bdy⟩ := pointerWidth y w n roomY
  obtain ⟨xa,xd⟩ := pointers x n
  obtain ⟨ya,yd⟩ := pointers y n
  have readX : 257<x.atIndex n := by unfold View.atIndex; omega
  have readY : 257<y.atIndex n := by unfold View.atIndex; omega
  have nw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have cw : bits ((n : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using addressWidth size
  have xsw : addressBits x.stride≤(w.env 0).width := addressWidth sx
  have ysw : addressBits y.stride≤(w.env 0).width := addressWidth sy
  have ow : bits (1:ℤ)≤(w.env 0).width := addressWidth (show 1≤w.hi by omega)
  obtain ⟨rx,dx,ry,dy⟩ := h
  obtain ⟨an,ad⟩ := ax
  obtain ⟨bn,bd⟩ := by'
  obtain ⟨awn,awd⟩ := wa
  obtain ⟨bwn,bwd⟩ := wb
  have awd' : addressBits a.den ≤ B := awd
  have bwd' : addressBits b.den ≤ B := bwd
  have safe : safeBlock w fetch m := by
    simp (disch := omega) [fetch,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,ite_eq_right,rx,ry,dx,dy,left,one,xa,xd,ya,yd,an,ad,bn,bd]; omega
  have touched : writesIn (Finset.Icc 95 102) fetch m := by simp [fetch,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (disch := omega) [fetch,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    rx,ry,dx,dy,left,one,xa,xd,ya,yd,an,ad,bn,bd]

private def numerator (p q : ℤ) (x y : ℚ) := p*((x.den : ℤ)*y.den)+(x.num*y.num)*q
private def denominator (q : ℤ) (x y : ℚ) := q*((x.den : ℤ)*y.den)

private theorem fraction (p q : ℤ) (x y : ℚ) (pos : 0<q) :
    ((numerator p q x y : ℤ) : ℚ)/denominator q x y = (p : ℚ)/q+x*y := by
  have xn := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x)
  have yn := (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp (Rat.num_div_den y)
  simp only [numerator,denominator,Int.cast_add,Int.cast_mul,Int.cast_natCast,xn,yn]
  field_simp

private theorem sumPath {w : Window} {m : Memory} {x y : ℚ} {p q : ℤ} {B S : ℕ}
    (ax : Rational.Pair m 98 x) (ay : Rational.Pair m 101 y) (pn : m 20=p) (qd : m 21=q)
    (hx : Rational.Width x B) (hy : Rational.Width y B) (wp : bits p≤S) (wq : bits q≤S)
    (room : 256<w.hi) (budget : S+(2*B+1)≤(w.env 0).width) :
    let t := evalBlock addTerm m
    Steps w (block addTerm) m t 6 ∧ SameOutside {20,21,103,104} m t ∧
      t 20=numerator p q x y ∧ t 21=denominator q x y ∧
      bits (t 20) ≤ S+(2*B+1) ∧ bits (t 21) ≤ S+(2*B+1) := by
  obtain ⟨xn,xd⟩ := ax
  obtain ⟨yn,yd⟩ := ay
  change m 99=(x.den : ℤ) at xd
  change m 102=(y.den : ℤ) at yd
  have A := Random.bits_mul_le x.num y.num
  have D := Random.bits_mul_le (x.den : ℤ) (y.den : ℤ)
  have l := Random.bits_mul_le p ((x.den : ℤ)*y.den)
  have r := Random.bits_mul_le (x.num*y.num) q
  have d := Random.bits_mul_le q ((x.den : ℤ)*y.den)
  obtain ⟨fn,fd⟩ := hx
  obtain ⟨gn,gd⟩ := hy
  have fd' : addressBits x.den ≤ B := fd
  have gd' : addressBits y.den ≤ B := gd
  have sum := Random.bits_add_le (L := S+2*B) (p*((x.den : ℤ)*y.den)) ((x.num*y.num)*q) (by omega) (by omega)
  have safe : safeBlock w addTerm m := by
    simp [addTerm,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,xn,xd,yn,yd,pn,qd]; omega
  have touched : writesIn {20,21,103,104} addTerm m := by simp [addTerm,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  simp [addTerm,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xn,xd,yn,yd,pn,qd,numerator,denominator]
  omega

private theorem headerKeep {x y m t} (h : Header m x y) (keep : SameOutside loopWrites m t) : Header t x y :=
  ⟨(keep 90 (by decide)).trans h.xBase,(keep 91 (by decide)).trans h.xStride,
   (keep 92 (by decide)).trans h.yBase,(keep 93 (by decide)).trans h.yStride⟩

private theorem storesKeep {n m t} {v : View} {x : Fin n → ℚ} (rep : v.stores m x) (above : 257<v.base)
    (keep : SameOutside loopWrites m t) : v.stores t x := by
  intro i
  have larg : 257<v.atIndex i.val := by unfold View.atIndex; omega
  have get (j : ℕ) (sep : 257<j) := keep j (by simp [loopWrites,show ctl=256 from rfl]; omega)
  exact ⟨(get _ larg).trans (rep i).num,(get _ (by omega)).trans (rep i).den⟩

private theorem loopPath {w : Window} (n : ℕ) (x y : Fin n → ℚ) (v u : View)
    (vx : v.fits w n) (vy : u.fits w n) (B S : ℕ) (wx : ∀ i, Rational.Width (x i) B)
    (wy : ∀ i, Rational.Width (y i) B) (m : Memory) (head : Header m v u)
    (rx : v.stores m x) (ry : u.stores m y) (rem : m 95=n) (one : m 96=1)
    (pos : 0 < m 21) (pw : bits (m 20)≤S) (qw : bits (m 21)≤S) (rank : n≤w.hi)
    (reg : 256<w.hi) (wide : S+n*(2*B+1)≤(w.env 0).width) :
    ∃ t, Steps w loopCode m t (20*n+3) ∧ SameOutside loopWrites m t ∧
      0 < t 21 ∧ bits (t 20)≤S+n*(2*B+1) ∧ bits (t 21)≤S+n*(2*B+1) ∧
      (t 20 : ℚ)/(t 21 : ℚ)=(x ⬝ᵥ y)+(m 20 : ℚ)/(m 21 : ℚ) := by
  induction n generalizing S m with
  | zero =>
    have off : ¬0 < m 95 := by rw [rem]; decide
    have blockEnd := Steps.whileDone (r := (95 : Fin 256)) (body := body) off reg (rem ▸ (show bits (0:ℤ) ≤ (w.env 0).width from Nat.zero_le _))
    refine ⟨_,blockEnd,(SameOutside.refl _ m).update (by simp [loopWrites]) 1,?_⟩
    simp [Finsupp.update_apply,show ctl=256 from rfl,dotProduct,pos,pw,qw]
  | succ n ih =>
    let j := Fin.last n
    have ix := vx.2.2 j; have iy := vy.2.2 j
    have budget : S+(2*B+1)+n*(2*B+1) = S+(n+1)*(2*B+1) := by rw [Nat.add_mul n 1,Nat.one_mul]; omega
    obtain ⟨load,f,cn,lx,ly⟩ := fetchPath head rem one (rx j) (ry j) vx.1 vy.1 rank vx.2.1 vy.2.1 ix iy
      (wx j) (wy j) (by omega)
    obtain ⟨sum,g,pn,qd,wn,wd⟩ := sumPath lx ly (f 20 (by decide)) (f 21 (by decide)) (wx j) (wy j)
      pw qw reg (by omega)
    let t := evalBlock addTerm (evalBlock fetch m)
    let t' := t.update ctl 1
    have whole := (f.mono (show Finset.Icc 95 102 ⊆ loopWrites by decide)).trans
      (g.mono (show {20,21,103,104} ⊆ loopWrites by decide))
    have back := whole.update (show ctl∈loopWrites by simp [loopWrites]) 1
    have ct : t' 95=n := by simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using (g 95 (by decide)).trans cn
    have ot : t' 96=1 := (by
      simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using
        (g 96 (by decide)).trans ((show evalBlock fetch m 96=m 96 by
          simp [fetch,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]).trans one))
    have np : t' 20=numerator (m 20) (m 21) (x j) (y j) := by simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using pn
    have dq : t' 21=denominator (m 21) (x j) (y j) := by simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using qd
    have newPos : 0 < t' 21 := by rw [dq]; unfold denominator; positivity
    have prefixFits (s : View) (h : s.fits w (n+1)) : s.fits w n := ⟨h.1,h.2.1,fun i => h.2.2 i.castSucc⟩
    obtain ⟨z,rest,frame,retPos,pBits,qBits,answer⟩ := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      (prefixFits v vx) (prefixFits u vy) (S+(2*B+1)) (fun i => wx i.castSucc) (fun i => wy i.castSucc)
      t' (headerKeep head back) (fun i => storesKeep rx vx.1 back i.castSucc)
      (fun i => storesKeep ry vy.1 back i.castSucc) ct ot newPos
      (by simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using wn)
      (by simpa [t',t,show ctl=256 from rfl,Finsupp.update_apply] using wd) (by omega) (budget ▸ wide)
    have on : 0 < m 95 := by rw [rem]; positivity
    have follow := Steps.whileMore (r := (95 : Fin 256)) on reg (rem ▸ addressWidth rank) (load.seq sum) rest
    refine ⟨z,?_,back.trans frame,retPos,budget ▸ pBits,budget ▸ qBits,?_⟩
    · rw [show 20*(n+1)+3 = 1+(11+6)+2+(20*n+3) by omega]; exact follow
    · rw [answer,np,dq,fraction _ _ _ _ pos]
      change _ = (∑ i, x i*y i) + _
      rw [Fin.sum_univ_castSucc]; dsimp [j,dotProduct]; ring

/-- Dot product of two read-only, possibly overlapping strided pair arrays.
The two views bound each accessed numerator and denominator. Only the
stated bank registers and compiler control may change. -/
theorem run {w : Window} {m : Memory} {n B : ℕ} (v u : View) (x y : Fin n → ℚ)
    (vx : v.fits w n) (vy : u.fits w n) (rank : m 94=n) (head : Header m v u)
    (rx : v.stores m x) (ry : u.stores m y) (wx : ∀ i, Rational.Width (x i) B) (wy : ∀ i, Rational.Width (y i) B)
    (dim : n≤w.hi) (reg : 256<w.hi) (wide : 1+n*(2*B+1)≤(w.env 0).width) :
    ∃ t k, Steps w code m t k ∧ k ≤ 41+20*n+30*(1+n*(2*B+1)) ∧ SameOutside writes m t ∧
      Rational.Pair t 10 (x ⬝ᵥ y) ∧ Rational.Width (x ⬝ᵥ y) (1+n*(2*B+1)) := by
  obtain ⟨start,f,p,q,c,o⟩ := setupPath rank dim reg
  obtain ⟨s,loop,g,pos,wp,wq,answer⟩ := loopPath n x y v u vx vy B 1 wx wy _ (headerKeep head f)
    (storesKeep rx vx.1 f) (storesKeep ry vy.1 f) c o (by rw [q]; decide)
    (by rw [p]; decide) (by rw [q]; decide) dim reg wide
  obtain ⟨t,k,norm,cost,keep,num,den,wn,wd⟩ := Normalize.run _ _ rfl rfl _ wp wq (by omega) reg wide
  simp only [p,q,Int.cast_zero,Int.cast_one,zero_div,add_zero] at answer
  rw [answer] at num den
  exact ⟨t,_,start.seq (loop.seq norm),by omega,(f.trans g).union_trans keep,⟨num,den⟩,⟨num ▸ wn,den ▸ wd⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.DotProduct
