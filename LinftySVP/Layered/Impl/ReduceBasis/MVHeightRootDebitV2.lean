import LinftySVP.Layered.Impl.ReduceBasis.MVRoot
import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit ArrayKernel C5

private theorem halve (a : Memory) (l r n : ℕ) (lo : a 53=(l : ℤ)) (hi : a 54=(r : ℤ))
    (lit : Literals a) (active : l+1<r) (capacity : r-l≤2*n) :
    ∃ (b : Memory) (l' r' : ℕ), Physical rootStep a b ∧ SameOutside rootRegs a b ∧ b 53=(l' : ℤ) ∧ b 54=(r' : ℤ) ∧
      b 55=((r'-l'-1 : ℕ) : ℤ) ∧ l'<r' ∧ r'-l'≤n := by
  let mid := (l+r)/2
  have lower : l < mid := by dsimp only [mid]; omega
  let u := evalBlock midpoint a
  have first := Physical.blockRun midpoint a (by simp [midpoint,Named.Op.lower])
  have au := evalBlock_frame (ops := midpoint) (m := a) (d := ({56,57} : Finset ℕ)) (by
    simp [midpoint,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have value : u 56=(mid : ℤ) := by
    simp [u,midpoint,mid,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lo,hi,lit.2.2]
  let test : I := .sub flag 57 114
  let v := (test.lower bank 0).eval u false
  have sub := Physical.instruction test u (by simp [test,Named.Op.lower])
  have uv : SameOutside {47} u v := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  have av : SameOutside {47,56,57} a v := (au.mono (by decide)).trans (uv.mono (by decide))
  have vm := (uv 56 (by decide)).trans value
  have vz := (av 44 (by decide)).trans lit.1
  have choice : ∃ (e : Memory) (l' r' : ℕ), Physical narrow u e ∧ SameOutside rootRegs a e ∧ e 53=(l' : ℤ) ∧ e 54=(r' : ℤ) ∧
      l'<r' ∧ r'-l'≤n := by
    by_cases on : 0<v flag.val
    · let op' := mov 54 56
      let e := (op'.lower bank 0).eval v false
      have run := Physical.instruction op' v (by simp [op',mov,Named.Op.lower])
      refine ⟨e,l,mid,sub.seq (Physical.yes (r := flag) on run),(av.mono (by decide)).update (by decide : 54∈rootRegs) _,?_,?_,lower,?_⟩
      · simp [e,op',mov,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,(av 53 (by decide)).trans lo]
      · simp [e,op',mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,vm,vz]
      · dsimp only [mid]; omega
    · let op' := mov 53 56
      let e := ((op'.lower bank 0).eval v false).update ctl 1
      have run := Physical.instruction op' v (by simp [op',mov,Named.Op.lower])
      refine ⟨e,mid,r,sub.seq (Physical.no (r := flag) on run),((av.mono (by decide)).update (by decide : 53∈rootRegs) _).update (by decide) 1,
        ?_,?_,(by (dsimp only [mid]; omega)),?_⟩
      · simp [e,op',mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,vm,vz]
      · simp [e,op',mov,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,(av 54 (by decide)).trans hi]
      · dsimp only [mid]; omega
  obtain ⟨e,l',r',chosen,fr,el,er,order,cap⟩ := choice
  have last := Physical.blockRun gap e (by simp [gap,dec,Named.Op.lower])
  have ef := evalBlock_frame (d := ({55} : Finset ℕ)) (ops := gap) (m := e)
    (by simp [gap,dec,writesIn,Named.Op.lower,bank,Op.writeAddress])
  refine ⟨_,l',r',first.seq (chosen.seq (last.seq (Physical.skip _))),fr.trans (ef.mono (by decide)),
    (ef _ (by decide)).trans el,(ef _ (by decide)).trans er,?_,order,cap⟩
  simp [gap,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,el,er,(fr 45 (by decide)).trans lit.2.1]; omega

/-- Bisection pays at most thirteen instructions per input bit, including
the guard and its two control transfers. -/
theorem sqrt_count (x : ℕ) (m : Memory) (src : m 114=(x : ℤ)) (lit : Literals m) :
    Executed.count (isqrt 114 fuel) m ≤ 7+13*x.size := by
  let loop := Named.Stmt.whilePos (55 : R) rootStep
  have go (k l r : ℕ) (a : Memory) (lo : a 53=(l : ℤ)) (hi : a 54=(r : ℤ))
      (remaining : a 55=((r-l-1 : ℕ) : ℤ)) (room : r-l≤2^k) (la : Literals a) :
      ∃ b, Physical loop a b ∧ Executed.count loop a≤3+13*k := by
    induction k generalizing l r a with
    | zero =>
      have off : ¬0<a 55 := by simp only [pow_zero] at room; rw [remaining]; omega
      exact ⟨_,Physical.stop off,(Executed.stop off).le⟩
    | succ k ih =>
      by_cases active : l+1<r
      · rw [pow_succ] at room
        obtain ⟨b,l',r',run,fr,bl,br,bk,_,cap⟩ := halve a l r (2^k) lo hi la active (by omega)
        let e := b.update ctl 1
        have reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
        obtain ⟨c,tail,bound⟩ := ih l' r' e ((reset _ (by decide)).trans bl) ((reset _ (by decide)).trans br)
          ((reset _ (by decide)).trans bk) cap (local_literals ((fr.update (by decide) 1).mono (by decide : rootRegs⊆locals 58)) la)
        have on : 0<a 55 := by rw [remaining]; omega
        have cost := Executed.straight_bound run (k := 10) (by rfl)
        refine ⟨_,Physical.more on run tail,?_⟩
        change Executed.count (.whilePos (55 : R) rootStep) a ≤ _
        rw [Executed.whileMore on run tail]; change 3+Executed.count rootStep a+Executed.count loop e≤_; omega
      · have off : ¬0<a 55 := by rw [remaining]; omega
        refine ⟨_,Physical.stop off,?_⟩
        rw [show Executed.count loop a=3 from Executed.stop off]; omega
  let os : Ops := [.const 53 0,.add 54 114 one,mov 55 114]
  let a := evalBlock os m
  have start := Physical.blockRun os m (by simp [os,mov,Named.Op.lower])
  have fr := evalBlock_frame (d := rootRegs) (ops := os) (m := m) (by simp [os,mov,rootRegs,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have vals : a 53=0 ∧ a 54=((x+1 : ℕ) : ℤ) ∧ a 55=(x : ℤ) := by
    simp [a,os,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src,lit.1,lit.2.1]
  obtain ⟨b,run,time⟩ := go x.size 0 (x+1) a vals.1 vals.2.1 (by simpa using vals.2.2)
    (by have := Nat.lt_size_self x; omega) (local_literals (fr.mono (by decide : rootRegs⊆locals 58)) lit)
  have save := Physical.instruction (mov fuel 53) b (by simp [mov,Named.Op.lower])
  change Physical (op (mov fuel 53)) b _ at save
  let fin := save.seq (Physical.skip _)
  change Executed.count (.seq (block os) (.seq loop (.seq (op (mov fuel 53)) .skip))) m≤_
  rw [Executed.seq start (run.seq fin),Executed.seq run fin,Executed.seq save (Physical.skip _),Executed.skip,
    Executed.block os m (by simp [os,mov,Named.Op.lower]),Executed.atom _ _ (by simp [mov,Named.Op.lower])]
  change 3+(Executed.count loop a+(1+0)) ≤ _; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
