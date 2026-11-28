import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFrame
import LinftySVP.Layered.Impl.ReduceBasis.MVPower

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def scaleParts : List Text := [block [.sub 179 zero Face.ratio,.ediv 179 179 (Face.ratio+1),.sub 179 zero 179],
  bitLength 179 levels,powerTwo levels Walk.scale,op (inc levels),powerTwo rank Walk.fuel]
def scaleWrites : Finset ℕ := {50,51,52,174,175,178,179,ctl}

theorem scale_path (v : Memory) (q : ℚ) (q0 : 0≤q) (d : ℕ) (rq : Rational.Pair v 132 q)
    (rk : v rank.val=(d : ℤ)) (lit : Literals v) :
    let k := (⌈q⌉₊).size
    ∃ u, Physical (seqs scaleParts) v u ∧ SameOutside scaleWrites v u ∧
      u levels.val=((k+1 : ℕ) : ℤ) ∧ u Walk.scale.val=((2^k : ℕ) : ℤ) ∧ u Walk.fuel.val=((2^d : ℕ) : ℤ) := by
  intro k
  let os : Ops := [.sub 179 zero Face.ratio,.ediv 179 179 (Face.ratio+1),.sub 179 zero 179]
  let a := evalBlock os v
  obtain ⟨start, va⟩ := Physical.blockFrame os v {179}
  have val : a 179= -((-q.num)/(q.den : ℤ)) := by
    simp [a,os,zero,Face.ratio,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit.1,rq.num,rq.den]
  obtain ⟨b,bits,ab,bk⟩ := bitLength_path 179 levels a (local_literals (va.mono (by decide : ({179} : Finset ℕ)⊆locals 180)) lit)
  change b levels.val=((a 179).natAbs.size : ℤ) at bk
  rw [val,ceil_size q0] at bk
  have vb : SameOutside scaleWrites v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have keepLit {u : Memory} (fr : SameOutside scaleWrites v u) : Literals u :=
    ⟨(fr _ (by decide)).trans lit.1,(fr _ (by decide)).trans lit.2.1,(fr _ (by decide)).trans lit.2.2⟩
  obtain ⟨c,scale,bc,pow⟩ := powerTwo_path levels Walk.scale k b bk (keepLit vb) (by decide) (by decide)
  have vc := vb.trans (bc.mono (by decide))
  let e := c.update 178 ((k+1 : ℕ) : ℤ)
  have lv : c 178=(k : ℤ) := (bc _ (by decide : 178∉({52,Walk.scale.val,ctl} : Finset ℕ))).trans bk
  have incLevel : Physical (op (inc levels)) c e := by
    simpa [e,op,inc,levels,one,Named.Op.lower,bank,Op.eval,lv,(keepLit vc).2.1] using
      Physical.instruction (inc levels) c (by simp [inc,Named.Op.lower])
  have ce : SameOutside {178} c e := (SameOutside.refl _ _).update (by decide : 178∈({178} : Finset ℕ)) _
  have ve := vc.trans (ce.mono (by decide))
  obtain ⟨u,fuel,eu,out⟩ := powerTwo_path rank Walk.fuel d e ((ve _ (by decide)).trans rk) (keepLit ve) (by decide) (by decide)
  exact ⟨_,start.seq (bits.seq (scale.seq (incLevel.seq (fuel.seq (Physical.skip _))))),ve.trans (eu.mono (by decide)),
    (eu _ (by decide)).trans (by simp [e,levels]),(eu _ (by decide)).trans ((ce _ (by decide)).trans pow),out⟩

theorem clear_input {m d B t V p s tp vp zp xp a b} (input : @Face.Input m d B t V p s tp vp a)
    (lay : Walk.Arrangement B V p s tp vp zp xp) (fr : SameOutside (vecTemps ∪ words zp d) a b) :
    Face.Input B t V p s tp vp b :=
  lay.keepInput input fr (by decide) (by decide) (fun _ h => (Finset.mem_Ico.mp h).1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
