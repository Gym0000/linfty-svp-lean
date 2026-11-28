import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBuffers
import LinftySVP.Layered.Impl.ReduceBasis.MVScalarPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel

def numBits (q : ℚ) := q.num.natAbs.size+q.den.size
def bumpParts : List Text := [bitLength metric 140,bitLength (metric+1) 141,op (.add 140 140 141),
  ifLT bitsMax 140 (op (mov bitsMax 140)) .skip,op (inc 227)]
def bumpRegs := integerScratch∪{47,140,141,207,227,ctl}

theorem bump_path {m : Memory} (q : ℚ) (i old : ℕ) (value : Rational.Pair m 108 q) (idx : m 227=(i : ℤ))
    (previous : m 207=(old : ℤ)) (lit : Literals m) :
    ∃ u, Physical (seqs bumpParts) m u ∧ SameOutside bumpRegs m u ∧ u 227=((i+1 : ℕ) : ℤ) ∧ u 207=(max old (numBits q) : ℕ) := by
  obtain ⟨a,num,ma,n⟩ := bitLength_path metric 140 m lit
  obtain ⟨b,den,ab,d⟩ := bitLength_path (metric+1) 141 a (local_literals (ma.mono (by decide : insert 140 integerScratch⊆locals 142)) lit)
  let c := b.update 140 (b 140+b 141)
  have add : Physical (op (.add 140 140 141)) b c := Physical.instruction _ _ (by simp [Named.Op.lower])
  let F := integerScratch∪({140,141} : Finset ℕ)
  have mc : SameOutside F m c := ((ma.mono (by decide)).trans (ab.mono (by decide))).update (by decide : 140∈F) _
  have numB : b 140=(q.num.natAbs.size : ℤ) := (ab _ (by decide)).trans (by change a 140=((m 108).natAbs.size : ℤ) at n; simpa [value.num] using n)
  have denA : a 109=(q.den : ℤ) := (ma _ (by decide)).trans value.den
  have denB : b 141=(q.den.size : ℤ) := by change b 141=((a 109).natAbs.size : ℤ) at d; simpa [denA] using d
  have val : c 140=(numBits q : ℤ) := by simp [c,numBits,Finsupp.update_apply,numB,denB]
  let D : Finset ℕ := {47,207,ctl}
  have move : ∃ u, Physical (ifLT bitsMax 140 (op (mov bitsMax 140)) .skip) c u ∧ SameOutside D c u ∧ u 207=(max old (numBits q) : ℕ) := by
    apply ifLT_path ((mc 207 (by decide)).trans previous) val (by decide) (by decide)
      (fun _ h => by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h)
    · intro less e ce
      have ex := (ce 140 (by decide)).trans val
      have zz := (ce 44 (by decide)).trans ((mc 44 (by decide)).trans lit.1)
      have go := Physical.instruction (mov bitsMax 140) e (by simp [mov,Named.Op.lower])
      refine ⟨_,go,(SameOutside.refl D e).update (by decide : 207∈D) _,?_⟩
      have le : old≤numBits q := by omega
      simp [mov,bitsMax,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ex,zz,max_eq_right le]
    · intro notLess e ce
      have le : numBits q≤old := by omega
      exact ⟨_,Physical.skip e,SameOutside.refl _ _,by simpa [max_eq_left le] using (ce 207 (by decide)).trans ((mc _ (by decide)).trans previous)⟩
  obtain ⟨e,bump,ce,width⟩ := move
  have eone : e 45=1 := (ce 45 (by decide)).trans ((mc _ (by decide)).trans lit.2.1)
  have current : e 227=(i : ℤ) := (ce _ (by decide)).trans ((mc _ (by decide)).trans idx)
  have tick := Physical.instruction (inc 227) e (by simp [inc,Named.Op.lower])
  let v := e.update 227 (e 227+e 45)
  have fr : SameOutside bumpRegs m v := ((mc.mono (by decide)).trans (ce.mono (by decide))).update (by decide : 227∈bumpRegs) _
  exact ⟨_,num.seq (den.seq (add.seq (bump.seq (tick.seq (Physical.skip _))))),fr,by simp [v,inc,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,current,eone],
    by simpa [v,inc,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using width⟩

def sortFeeRegs := integerScratch∪{140,141,142,143,216}
theorem sort_fee_path (n d b ops pk : ℕ) (v : Memory) (ct : v Sort.n.val=(n : ℤ)) (dim : v rank.val=(d : ℤ))
    (bits : v bitsMax.val=(b : ℤ)) (lit : Literals v) (meter : Ledger v ops pk) :
    ∃ u, Physical sortCharge v u ∧ SameOutside sortFeeRegs v u ∧ Ledger u (ops+sortingFee n b d) pk := by
  obtain ⟨a,bit,va,nn⟩ := bitLength_path Sort.n 140 v lit
  have nA : a 140=(n.size : ℤ) := by simpa [ct] using nn
  have num : a 206=(n : ℤ) := (va _ (by decide)).trans ct
  have rankA : a 161=(d : ℤ) := (va _ (by decide)).trans dim
  have maxA : a 207=(b : ℤ) := (va _ (by decide)).trans bits
  have oneA : a 45=1 := (va _ (by decide)).trans lit.2.1
  have twoA : a 46=2 := (va _ (by decide)).trans lit.2.2
  have opsA : a 216=(ops : ℤ) := (va _ (by decide)).trans meter.1
  let os : Ops := [inc 140,.add 141 Sort.n one,.mul 140 140 141,.add 142 bitsMax rank,
    .add 142 142 two,.mul 142 142 142,.mul 142 142 142,.mul 142 142 142,.const 143 64,
    .mul 142 142 143,.mul 140 140 142,.add ledger ledger 140]
  let u := evalBlock os a
  obtain ⟨pay, au⟩ := Physical.blockFrame os a sortFeeRegs
  have fr := (va.mono (show insert 140 integerScratch⊆sortFeeRegs by decide)).trans au
  refine ⟨_,bit.seq (pay.seq (Physical.skip _)),fr,?_,(fr _ (by decide)).trans meter.2⟩
  simp [u,os,inc,ledger,bitsMax,rank,Sort.n,one,two,C5.arithmeticFee,sortingFee,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    opsA,num,maxA,rankA,oneA,twoA,nA]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
