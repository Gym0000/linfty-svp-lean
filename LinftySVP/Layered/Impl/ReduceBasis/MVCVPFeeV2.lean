import LinftySVP.Layered.Impl.ReduceBasis.MVWalkBodyFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPWork
import LinftySVP.Layered.Impl.ReduceBasis.MVRankCopiesDebitV2

/-! The complete CVPP body at its actual count, along the same run as
`CVP.body_path`. The first face, the zero fill, the ceiling, both powers of
two, every level's control and the closing guard are paid inside the frozen
`cvp` work: the first walk's reserve grows with the bit length of its scale,
which is exactly the number of levels. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem fillZero_count {d : ℕ} (dst : R) (p : ℕ) (m : Memory) (hi : 257<p) (dh : 120≤dst.val)
    (base : m dst.val=(p : ℤ)) (dim : m rank.val=(d : ℤ)) (lit : Literals m) :
    Executed.count (fillZero dst) m ≤ 5+7*d := by
  let P (_ : ℕ) (v : Memory) := v dst.val=(p : ℤ)
  let W := vecBodyTemps∪words p d
  have no (r : ℕ) (lo : r≤256) (tmp : r∉vecBodyTemps) : r∉W := by simp [W,tmp,words]; omega
  have quiet : dst.val∉vecBodyTemps := by
    have := dst.isLt; simp [vecBodyTemps,vecTemps,locals,show ctl=256 from rfl]; omega
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : P k a) : P k b :=
    (f _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h
  have visit (j : Fin d) (a : Memory) (h : P j.val a) (ix : a 116=(j.val : ℤ)) (_ : a 117=((d-j.val : ℕ) : ℤ))
      (_ : a 45=1) : ∃ b, Physical (setZ dst 116 zero) a b ∧ SameOutside W a b ∧ P (j.val+1) b ∧
        Executed.count (setZ dst 116 zero) a ≤ 2 := by
    obtain ⟨c,write,bc,_⟩ := setZ_path dst 116 zero a p j.val (a zero.val) h ix rfl (by decide)
    have sub : ({48,p+j.val} : Finset ℕ)⊆W := by
      intro k hk; rcases Finset.mem_insert.mp hk with rfl|eq
      · exact Finset.mem_union_left _ (by decide)
      · obtain rfl := Finset.mem_singleton.mp eq; exact Finset.mem_union_right _ (by simp [words,j.isLt])
    exact ⟨c,write,bc.mono sub,(bc _ (by have := no _ dst.isLt.le quiet; simp only [W] at this ⊢; exact fun x => this (sub x))).trans h,
      Executed.straight_bound write (k := 2) rfl⟩
  have upper := Executed.times_const (i := 116) (k := 117) (len := rank) (t := setZ dst 116 zero) (P := P) (D := W) 2
    (by decide) (by decide) (by decide) (by decide) (no 116 (by decide) (by decide)) (no 117 (by decide) (by decide))
    (no 45 (by decide) (by decide)) stable visit m base dim lit.1 lit.2.1
  change Executed.count (times 116 117 rank (setZ dst 116 zero)) m ≤ _
  omega

namespace CVP

theorem scale_count (v : Memory) (q : ℚ) (q0 : 0≤q) (d : ℕ) (rq : Rational.Pair v 132 q)
    (rk : v rank.val=(d : ℤ)) (lit : Literals v) :
    Executed.count (seqs scaleParts) v ≤ 23+10*(⌈q⌉₊).size+5*d := by
  let k := (⌈q⌉₊).size
  let os : Ops := [.sub 179 zero Face.ratio,.ediv 179 179 (Face.ratio+1),.sub 179 zero 179]
  let a := evalBlock os v
  have start := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have va := evalBlock_frame (m := v) (d := ({179} : Finset ℕ)) (ops := os) (by
    simp [os,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have den : v 133=(q.den : ℤ) := rq.den
  have val : a 179= -((-q.num)/(q.den : ℤ)) := by
    simp [a,os,zero,Face.ratio,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit.1,rq.num,den]
  have litA := local_literals (va.mono (by decide : ({179} : Finset ℕ)⊆locals 180)) lit
  obtain ⟨b,bits,ab,bk⟩ := bitLength_path 179 levels a litA
  have bitsC := Executed.paid (SlideMeasure.bitMeter 179 levels (a 179)) (show Literals a ∧ a (179 : R).val=a 179 from ⟨litA,rfl⟩)
  change Executed.count (bitLength 179 levels) a ≤ 9+5*(a 179).natAbs.size at bitsC
  rw [val,ceil_size q0] at bitsC
  change b levels.val=((a 179).natAbs.size : ℤ) at bk
  rw [val,ceil_size q0] at bk
  have vb : SameOutside scaleWrites v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have keepLit {u : Memory} (fr : SameOutside scaleWrites v u) : Literals u :=
    ⟨(fr _ (by decide)).trans lit.1,(fr _ (by decide)).trans lit.2.1,(fr _ (by decide)).trans lit.2.2⟩
  obtain ⟨c,scale,bc,_⟩ := powerTwo_path levels Walk.scale k b bk (keepLit vb) (by decide) (by decide)
  have scaleC := powerTwo_count levels Walk.scale k b bk (keepLit vb) (by decide) (by decide)
  have vc := vb.trans (bc.mono (by decide))
  let e := c.update 178 ((k+1 : ℕ) : ℤ)
  have lv : c 178=(k : ℤ) := (bc _ (by decide : 178∉({52,Walk.scale.val,ctl} : Finset ℕ))).trans bk
  have incLevel : Physical (op (inc levels)) c e := by
    simpa [e,op,inc,levels,one,Named.Op.lower,bank,Op.eval,lv,(keepLit vc).2.1] using
      Physical.instruction (inc levels) c (by simp [inc,Named.Op.lower])
  have ce : SameOutside {178} c e := (SameOutside.refl _ _).update (by decide : 178∈({178} : Finset ℕ)) _
  have ve := vc.trans (ce.mono (by decide))
  obtain ⟨u,fuel,_,_⟩ := powerTwo_path rank Walk.fuel d e ((ve _ (by decide)).trans rk) (keepLit ve) (by decide) (by decide)
  have fuelC := powerTwo_count rank Walk.fuel d e ((ve _ (by decide)).trans rk) (keepLit ve) (by decide) (by decide)
  have incC : Executed.count (op (inc levels)) c=1 := Executed.atom _ c (by simp [inc,Named.Op.lower])
  have t4 := fuel.seq (Physical.skip _)
  have t3 := incLevel.seq t4
  have t2 := scale.seq t3
  have t1 := bits.seq t2
  change Executed.count (.seq (block os) (.seq (bitLength 179 levels) (.seq (powerTwo levels Walk.scale)
    (.seq (op (inc levels)) (.seq (powerTwo rank Walk.fuel) .skip))))) v ≤ _
  rw [Executed.seq start t1,Executed.seq bits t2,Executed.seq scale t3,Executed.seq incLevel t4,
    Executed.seq_skip fuel,Executed.block os v (by simp [os,Named.Op.lower]),incC]
  change 3+(_+(_+(1+_))) ≤ _
  omega

theorem sweep_count_path {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (layout : Walk.Arrangement B V p s tp vp zp xp) (z : Coeff d) (vec : CoeffAt a zp z)
    (j scale ops pk : ℕ) (nReg : a levels.val=((j+1 : ℕ) : ℤ)) (scaleReg : a Walk.scale.val=(scale : ℤ))
    (fuel : a Walk.fuel.val=((2^d : ℕ) : ℤ)) (cur : a current.val=(zp : ℤ)) (res : a residual.val=(xp : ℤ))
    (cash : Ledger a ops pk) :
    ∃ u, Physical sweep a u ∧
      Executed.count sweep a+(36+16*scale.size+32*d) ≤ (Dyadic.descend B V t (j+1) scale z).localOps := by
  induction j using Nat.strong_induction_on generalizing a z scale ops pk with
  | h j ih =>
    obtain ⟨k,hk⟩ : ∃ k, 2^d=k+1 := ⟨2^d-1,by have := Nat.one_le_two_pow (n := d); omega⟩
    let w := C5.walk B V t scale (2^d) z
    obtain ⟨b,walk,ab,zB,bill,hb⟩ := Walk.body_path input layout scale (2^d) z cur res scaleReg fuel vec ops pk cash
    have wc := Walk.body_count input layout scale k z cur res scaleReg (by rw [fuel,hk]) vec ops pk cash
    rw [← hk,Walk.walk_work] at wc
    change _ ≤ w.localOps at wc
    have reg (p : R) (free : p.val∉Walk.bodyRegs) := Walk.body_reg layout.above layout.residual ab p free
    have sc : b 174=(scale : ℤ) := (reg Walk.scale (by decide)).trans scaleReg
    have lv : b 178=((j+1 : ℕ) : ℤ) := (reg levels (by decide)).trans nReg
    let os : Ops := [.ediv Walk.scale Walk.scale two,dec levels]
    let c := evalBlock os b
    let e := c.update ctl 1
    have tick := Physical.blockRun os b (by simp [os,dec,Named.Op.lower])
    have lenE : e levels.val=(j : ℤ) := by
      simp [e,c,os,Walk.scale,levels,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        show ctl=256 from rfl,lv,hb.literals.2.1]
    have on : 0 < a levels.val := by rw [nReg]; positivity
    have first : Physical (seqs [Walk.body,block os]) a c := walk.seq (tick.seq (Physical.skip _))
    have front : Executed.count (seqs [Walk.body,block os]) a=Executed.count Walk.body a+2 := by
      rw [Executed.pair_count walk tick,Executed.block os b (by simp [os,dec,Named.Op.lower])]
      rfl
    cases j with
    | zero =>
      have off : ¬0 < e levels.val := by rw [lenE]; decide
      let tail := Physical.stop (r := levels) (a := seqs [Walk.body,block os]) off
      refine ⟨_,Physical.more on first tail,?_⟩
      change Executed.count (.whilePos levels (seqs [Walk.body,block os])) a+_ ≤ _
      rw [Executed.whileMore on first tail,front,Executed.stop off]
      have model : (Dyadic.descend B V t (0+1) scale z).localOps=w.localOps := by
        simp [Dyadic.descend,w,Bind.bind,Pure.pure,paid]
      rw [model]
      omega
    | succ j =>
      have bc := evalBlock_frame (ops := os) (m := b) (d := ({174,178,ctl} : Finset ℕ)) (by
        simp [os,Walk.scale,levels,dec,writesIn,Named.Op.lower,bank,Op.writeAddress])
      have be := bc.update (by decide : ctl∈({174,178,ctl} : Finset ℕ)) 1
      have scE : e Walk.scale.val=((scale/2 : ℕ) : ℤ) := by
        simp [e,c,os,Walk.scale,levels,dec,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,sc,hb.literals.2.2]
      have eReg (i : R) (free : i.val∉({174,178,ctl} : Finset ℕ)) (other : i.val∉Walk.bodyRegs) := (be i.val free).trans (reg i other)
      have hE := keep_input hb be (by decide) (by decide)
      have zE := zB.bank be (by decide)
      have fuelE := (eReg Walk.fuel (by decide) (by decide)).trans fuel
      have curE := (eReg current (by decide) (by decide)).trans cur
      have resE := (eReg residual (by decide) (by decide)).trans res
      have cashE := bill.keep be (by decide) (by decide)
      obtain ⟨u,tail,rest⟩ := ih j (Nat.lt_succ_self _) hE w.out zE (scale/2) _ _ lenE scE fuelE curE resE cashE
      refine ⟨u,Physical.more on first tail,?_⟩
      change Executed.count (.whilePos levels (seqs [Walk.body,block os])) e+_ ≤ _ at rest
      change Executed.count (.whilePos levels (seqs [Walk.body,block os])) a+_ ≤ _
      rw [Executed.whileMore on first tail,front]
      have model : (Dyadic.descend B V t (j+1+1) scale z).localOps=
          w.localOps+(Dyadic.descend B V t (j+1) (scale/2) w.out).localOps := by
        simp [Dyadic.descend,w,Bind.bind]
      rw [model]
      have half : (scale/2).size ≤ scale.size := Nat.size_le_size (Nat.div_le_self _ _)
      change 3+(_+2)+Executed.count (.whilePos levels (seqs [Walk.body,block os])) e+_ ≤ _
      omega


theorem body_count {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (lay : Walk.Arrangement B V p s tp vp zp xp) (cp : a current.val=(zp : ℤ)) (rp : a residual.val=(xp : ℤ))
    (ops pk : ℕ) (cash : Ledger a ops pk) :
    Executed.count body a ≤ (C5.cvp B V t).work := by
  let k := height B V t
  obtain ⟨b,first,ab,sel,price⟩ := Face.body_path B t V input ops pk cash
  have faceC := Face.body_debit B t V input ops pk cash
  have small : (if V=[] then 8 else 0) ≤ 8 := by split <;> omega
  have hb := input.keep ab
  obtain ⟨c,clear,bc,zero⟩ := fillZero_path current zp b lay.above (by decide) ((ab _ (by decide)).trans cp)
    hb.matrix.columns hb.literals
  have zeroC := fillZero_count current zp b lay.above (by decide) ((ab _ (by decide)).trans cp)
    hb.matrix.columns hb.literals
  have hc := clear_input hb lay bc
  have saved (i : R) (hi : 120 ≤ i.val) := outside_cursor lay.above bc i hi
  have pair : Rational.Pair c 132 (C5.face B t V).out.1 :=
    ⟨(saved 132 (by decide)).trans sel.ratioVal.num,(saved 133 (by decide)).trans sel.ratioVal.den⟩
  obtain ⟨e,init,ce,lv,sc,fu⟩ := scale_path c _ (Face.nonneg B t V) d pair hc.matrix.columns hc.literals
  have scaleC := scale_count c _ (Face.nonneg B t V) d pair hc.matrix.columns hc.literals
  have he := keep_input hc ce (by decide) (by decide)
  have curr := (ce current.val (by decide)).trans ((saved current (by decide)).trans ((ab _ (by decide)).trans cp))
  have outp := (ce residual.val (by decide)).trans ((saved residual (by decide)).trans ((ab _ (by decide)).trans rp))
  have cashC := Ledger.mk ((saved ledger (by decide)).trans price.1) ((saved peak (by decide)).trans price.2)
  obtain ⟨_,loop,sweepC⟩ := sweep_count_path he lay 0 (zero.bank ce (by decide)) k (2^k) _ _
    lv sc fu curr outp (cashC.keep ce (by decide) (by decide))
  have run := Physical.append (xs := scaleParts) (ys := [sweep]) init (loop.seq (Physical.skip _))
  have sz : (2^k).size=k+1 := Nat.size_pow
  have model := model_eq B V t
  have workEq : (C5.cvp B V t).work=(C5.face B t V).localOps+(tailResult B V t).localOps := by
    rw [Run.work,calls_nil,model]; simp
  have faceW : (C5.face B t V).work=(C5.face B t V).localOps := by simp [Run.work,Face.no_calls]
  have tailEq : (tailResult B V t).localOps=(Dyadic.descend B V t (k+1) (2^k) 0).localOps := rfl
  have rc := clear.seq run
  change Executed.count (seqs ([Face.body,fillZero current]++(scaleParts++[sweep]))) a ≤ _
  rw [Executed.append_count (xs := [Face.body,fillZero current]) (ys := scaleParts++[sweep])
    (first.seq (clear.seq (Physical.skip _))) run, Executed.pair_count first clear,
    Executed.append_single_count (xs := scaleParts) init loop]
  rw [sz] at sweepC
  have kle : (⌈(C5.face B t V).out.1⌉₊).size=k := rfl
  rw [kle] at scaleC
  omega

end CVP
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
