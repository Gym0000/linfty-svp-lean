import LinftySVP.Layered.Impl.ReduceBasis.MVScalarPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

def locals (n : ℕ) := insert ctl (Finset.Ico 10 n \ Finset.Icc 44 46)

theorem local_literals {n : ℕ} {a b : Memory} (f : SameOutside (locals n) a b) (h : Literals a) : Literals b :=
  ⟨(f 44 (by simp [locals,show ctl=256 from rfl])).trans h.1,
   (f 45 (by simp [locals,show ctl=256 from rfl])).trans h.2.1,
   (f 46 (by simp [locals,show ctl=256 from rfl])).trans h.2.2⟩

theorem outside_reg {n} (r : R) (hi : n≤r.val) : r.val∉locals n := by
  have := r.isLt; simp [locals,show ctl=256 from rfl]; omega
theorem outside_data {n i} (small : n≤257) (hi : 257 < i) : i∉locals n := by
  simp [locals,show ctl=256 from rfl]; omega

theorem getZ_path (dst base i : R) (m : Memory) (p j : ℕ) (heap : p=0 ∨ 257<p)
    (bp : m base.val=(p : ℤ)) (ix : m i.val=(j : ℤ)) :
    ∃ v, Physical (getZ dst base i) m v ∧ SameOutside (insert dst.val (locals 50)) m v ∧
      v dst.val=(if p=0 then 0 else m (p+j)) := by
  let D := insert dst.val (locals 50)
  by_cases hp : p=0
  · subst p
    have path := Physical.instruction (.const dst 0) m (by simp [Named.Op.lower])
    refine ⟨_,Physical.no (by simp [bp]) path,?_,?_⟩
    · simpa [Named.Op.lower,bank,Op.eval] using
        ((SameOutside.refl D m).update (Finset.mem_insert_self ..) 0).update
          (show ctl∈D by simp [D,locals]) 1
    · have ne : dst.val≠ctl := by have := dst.isLt; change _≠256; omega
      simp [Finsupp.update_apply,ne,Named.Op.lower,bank,Op.eval]
  · let os : Ops := [.add addr base i,.load dst addr]
    have on : 0 < m base.val := by rw [bp]; exact_mod_cast Nat.pos_of_ne_zero hp
    have go := Physical.blockRun os m (by simp [os,Named.Op.lower])
    have wf : writesIn D os m := by
      simp [os,D,addr,writesIn,Named.Op.lower,bank,Op.writeAddress,locals]
    have eq : ((p : ℤ)+j).toNat=p+j := by omega
    exact ⟨_,Physical.yes on go,evalBlock_frame wf,by
        simp (disch := omega) [os,addr,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp,ix,eq,hp,ite_eq_right]⟩

/-- Arithmetic operands are copied into the old rational ABI before running
the normalized kernel. The result may overwrite either operand. -/
theorem qbin_path (k : Rational.Kind) (dst a b : R) (m : Memory) (x y : ℚ)
    (lit : Literals m) (ha : Rational.Pair m a.val x) (hb : Rational.Pair m b.val y)
    (ad : (a+1).val=a.val+1) (bd : (b+1).val=b.val+1) (dd : (dst+1).val=dst.val+1)
    (ah : 49<a.val) (bh : 49<b.val) (dh : 49<dst.val) :
    ∃ v, Physical (qbin k dst a b) m v ∧
      SameOutside (insert dst.val (insert (dst.val+1) (locals 44))) m v ∧
      Rational.Pair v dst.val (k.value x y) := by
  let prep := qmov 10 a ++ qmov 12 b
  let s := evalBlock prep m
  let D := insert dst.val (insert (dst.val+1) (locals 44))
  obtain ⟨first, f⟩ := Physical.blockFrame prep m (locals 44)
  have xx : Rational.Pair s 10 x := by
    constructor <;> simp (disch := omega) [s,prep,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ad,bd,lit.1,ha.num,ha.den,ite_eq_right]
  have yy : Rational.Pair s 12 y := by
    constructor <;> simp (disch := omega) [s,prep,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ad,bd,lit.1,hb.num,hb.den,ite_eq_right]
  let B := max (max (bits x.num) (bits (x.den : ℤ))) (max (bits y.num) (bits (y.den : ℤ)))
  let price : Budget := ⟨68+60*B,257,2*B+1⟩
  obtain ⟨u,mid,fu,out⟩ := Physical.exists_result price
    (P := fun u => SameOutside Normalize.writes s u ∧ Rational.Pair u 10 (k.value x y)) (by
      intro w hw
      obtain ⟨u,j,st,bd,fr,v,_⟩ := Rational.run k x y B xx yy
        ⟨by dsimp [B]; omega,by dsimp [B]; omega⟩ ⟨by dsimp [B]; omega,by dsimp [B]; omega⟩ hw.1 hw.2
      exact ⟨u,j,st,bd,fr,v⟩)
  have together := f.trans (fu.mono (by decide))
  let os := qmov dst 10
  have last := Physical.blockRun os u (by simp [os,qmov,mov,Named.Op.lower])
  have fr : SameOutside D u (evalBlock os u) := evalBlock_frame (by
    simp [D,os,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress,dd])
  have fd : locals 44⊆D := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  refine ⟨_,first.seq (mid.seq (last.seq (Physical.skip _))),(together.mono fd).trans fr,?_⟩
  have ud := out.den
  change u 11=_ at ud
  constructor <;> simp (disch := omega) [os,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,dd,(local_literals together lit).1,out.num,ud,ite_eq_right]

/-- Rational register operations with statically known operand locations. -/
theorem qbinAt (k : Rational.Kind) (dst a b : R) {m : Memory} {x y : ℚ}
    (lit : Literals m) (ha : Rational.Pair m a.val x) (hb : Rational.Pair m b.val y)
    (ad : (a+1).val=a.val+1 := by decide) (bd : (b+1).val=b.val+1 := by decide)
    (dd : (dst+1).val=dst.val+1 := by decide) (ah : 49<a.val := by decide)
    (bh : 49<b.val := by decide) (dh : 49<dst.val := by decide) :
    ∃ v, Physical (qbin k dst a b) m v ∧ SameOutside (insert dst.val (insert (dst.val+1) (locals 44))) m v ∧
      Rational.Pair v dst.val (k.value x y) :=
  qbin_path k dst a b m x y lit ha hb ad bd dd ah bh dh

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
