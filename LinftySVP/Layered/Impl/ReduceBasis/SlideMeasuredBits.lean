import LinftySVP.Layered.Impl.ReduceBasis.SlideMeasuredTimes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMeasure
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def bitsWrites (dst : R) : Finset ℕ := {50,51,dst.val,ctl}
private def digits (k acc : ℕ) (m : Memory) := Literals m ∧ m 50=(k : ℤ) ∧ m 51=(acc : ℤ)
private def tick : Ops := [.ediv 50 50 two,inc 51]

private theorem divide (k acc : ℕ) :
    SlideSteps.Fragment (Layered.block tick) {50,51,ctl} (digits k acc) (digits (k/2) (acc+1)) := by
  apply Fragment.uniformBlock (det := by simp [tick,inc,Named.Op.lower])
  · intro u v h g
    simp [tick,inc,two,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.1.2.1,h.1.2.2,h.2.1,h.2.2,g.1.2.1,g.1.2.2,g.2.1,g.2.2]
  · intro u h
    refine ⟨evalBlock_frame (by simp [tick,inc,two,one,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [digits,Literals,tick,inc,two,one,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
      h.1.1,h.1.2.1,h.1.2.2,h.2.1,h.2.2,Int.natCast_ediv]

private theorem digitLoop (k acc : ℕ) :
    Paid (.whilePos 50 (Layered.block tick)) {50,51,ctl} (digits k acc) (digits 0 (acc+k.size)) (3+5*k.size) := by
  induction k using Nat.strong_induction_on generalizing acc with
  | h k ih =>
    have clear (k acc : ℕ) (u) (h : digits k acc u) : digits k acc (u.update ctl 1) := by
      simpa [digits,Literals,show ctl=256 from rfl,Finsupp.update_apply] using h
    by_cases z : k=0
    · subst k; simp only [Nat.size_zero,Nat.add_zero,Nat.mul_zero]
      exact Paid.done (x := 0) (by decide) (fun _ h => h.2.1) (by simp) (clear 0 acc)
    · have pos : 0<k := by omega
      have tag := Gamma.Range.size_halve pos
      have one := Paid.block (divide k acc) (by simp [tick,inc,Named.Op.lower])
      have more := Paid.more (r := 50) (x := (k : ℤ)) (by positivity) (fun _ (h : digits k acc _) => h.2.1)
        (by simp : ctl∈({50,51,ctl} : Finset ℕ)) (clear (k/2) (acc+1)) one
        (ih (k/2) (Nat.div_lt_self pos (by decide)) (acc+1))
      have after : acc+1+(k/2).size=acc+k.size := by omega
      rw [after] at more
      exact more.widen (fun _ => id) (fun _ => id) (by simp [tick]; omega)

private theorem sign (src : R) (x : ℤ) :
    SlideSteps.Fragment (.ifPos src (op (mov 50 src)) (op (.sub 50 zero src))) {50,ctl}
      (fun u => Literals u ∧ u src.val=x) (fun u => Literals u ∧ u 50=(x.natAbs : ℤ)) := by
  let Q (u : Memory) := Literals u ∧ u 50=(x.natAbs : ℤ)
  by_cases pos : 0<x
  · apply Fragment.yes pos (fun _ h => h.2)
    apply SlideSwitch.atom (det := by simp [mov,Named.Op.lower])
    · intro u v h g; simp [mov,zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2,g.2,h.1.1,g.1.1]
    · intro u h
      have eq := (Int.natAbs_of_nonneg pos.le)
      refine ⟨by simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
        ((SameOutside.refl ({50,ctl} : Finset ℕ) u).update (by simp : 50∈({50,ctl} : Finset ℕ)) (u src.val+u 44)),?_⟩
      simp [Literals,mov,zero,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1.1,h.1.2.1,h.1.2.2,h.2,eq]
  · apply Fragment.no (x := x) pos (fun _ h => h.2) (by simp)
      (fun u (h : Q u) => by simpa [Q,Literals,show ctl=256 from rfl,Finsupp.update_apply] using h)
    apply SlideSwitch.atom (det := by simp [zero,Named.Op.lower])
    · intro u v h g; simp [zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2,g.2,h.1.1,g.1.1]
    · intro u h
      have eq : (x.natAbs : ℤ) = -x := by omega
      refine ⟨by simpa [zero,Named.Op.lower,bank,Op.eval] using
        ((SameOutside.refl ({50,ctl} : Finset ℕ) u).update (by simp : 50∈({50,ctl} : Finset ℕ)) (u 44-u src.val)),?_⟩
      simp [Q,Literals,zero,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1.1,h.1.2.1,h.1.2.2,h.2,eq]

theorem bitMeter (src dst : R) (x : ℤ) :
    Paid (MV.bitLength src dst) (bitsWrites dst) (fun u => Literals u ∧ u src.val=x)
      (fun u => u dst.val=(x.natAbs.size : ℤ)) (9+5*x.natAbs.size) := by
  let E := bitsWrites dst
  let P (u : Memory) := Literals u ∧ u 50=(x.natAbs : ℤ)
  let Q (u : Memory) := digits 0 x.natAbs.size u
  have sg := SlideStraightCost.paid (sign src x) (show SlideStraightCost.price (.ifPos src (op (mov 50 src)) (op (.sub 50 zero src)))=some 4 from rfl)
  have first := SlideInstall.keepPaid sg (E := E) (by intro i hi; simp [E,bitsWrites] at *; tauto)
    (fun _ h => h) (fun _ _ _ _ h => h)
  have init : SlideSteps.Fragment (op (.const 51 0)) E P (digits x.natAbs 0) := by
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intros; rfl
    · intro u h
      refine ⟨by simpa [Named.Op.lower,bank,Op.eval] using ((SameOutside.refl E u).update (by simp [E,bitsWrites] : 51∈E) 0),?_⟩
      simp [digits,Literals,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1,h.1.2.1,h.1.2.2,h.2]
  have start := SlideStraightCost.paid init (show SlideStraightCost.price (op (.const 51 0))=some 1 from rfl)
  have loop := SlideInstall.keepPaid (digitLoop x.natAbs 0) (E := E) (by intro i hi; simp [E,bitsWrites] at *; tauto)
    (fun _ h => h) (Q' := Q) (fun _ _ _ _ out => by simpa [Q] using out)
  have move : SlideSteps.Fragment (op (mov dst 51)) E Q (fun u => u dst.val=(x.natAbs.size : ℤ)) := by
    apply SlideSwitch.atom (det := by simp [mov,Named.Op.lower])
    · intro u v h g; simp [mov,zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1.1,g.1.1,h.2.2,g.2.2]
    · intro u h
      refine ⟨by simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
        ((SameOutside.refl E u).update (by simp [E,bitsWrites] : dst.val∈E) (u 51+u 44)),?_⟩
      simp [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1,h.2.2]
  have done := SlideStraightCost.paid (move.seq (SlideSwitch.skip _ _))
    (show SlideStraightCost.price (.seq (op (mov dst 51)) .skip)=some 1 from rfl)
  exact (first.seq (start.seq (loop.seq done))).widen (fun _ => id) (fun _ => id) (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMeasure
