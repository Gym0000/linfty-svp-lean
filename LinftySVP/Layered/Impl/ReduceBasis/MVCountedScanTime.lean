import LinftySVP.Layered.Impl.ReduceBasis.MVExecutedCount
import LinftySVP.Layered.Impl.ReduceBasis.MVCounted

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
open Algorithm Structured Kit ArrayKernel

@[simp] theorem skip (a : Memory) : count .skip a=0 := of_steps (Steps.skip (⟨0,0,0⟩ : Budget).window a)

theorem stop {r : R} {t : Text} {u : Memory} (off : ¬0<u r.val) :
    count (.whilePos r t) u=3 := by
  let b := Physical.control 3 (u r.val)
  exact of_steps (Steps.whileDone (body := t) off b.fits_window.1 b.fits_window.2)

def controls : Finset ℕ := {148,149,ctl}

/-- Charge every guard, tick and transfer in the actual shared table scanner.
Both scan bodies below have a fixed charge on the inputs used here. -/
theorem times_exact (t : Text) (N c : ℕ) (P : Memory → Prop)
    (stable : ∀ {a b}, SameOutside controls a b → P a → P b)
    (one : ∀ a, P a → a 45=1)
    (visit : ∀ (i : Fin N) (a : Memory), P a → a 148=(i.val : ℤ) → a 149=((N-i.val : ℕ) : ℤ) →
      ∃ b, Physical t a b ∧ count t a=c ∧ P b ∧ b 148=a 148 ∧ b 149=a 149)
    (a : Memory) (pre : P a) (num : a 187=(N : ℤ)) (zero : a 44=0) :
    count (times 148 149 187 t) a=5+(5+c)*N := by
  let tick : Ops := [inc 148,dec 149]
  let body := Named.Stmt.seq t (Layered.block tick)
  let loop := Named.Stmt.whilePos (149 : R) body
  have step (rem i : ℕ) (eq : i+rem=N) (u : Memory) (h : P u) (ix : u 148=(i : ℤ)) (n : u 149=(rem : ℤ)) :
      ∃ v, Physical loop u v ∧ count loop u=3+(5+c)*rem := by
    induction rem generalizing i u with
    | zero =>
      have off : ¬0<u 149 := by omega
      exact ⟨_,Physical.stop off,by simpa [loop,body] using stop (t := body) (r := (149 : R)) off⟩
    | succ rem ih =>
      have hi : i<N := by omega
      have on : 0<u 149 := by omega
      obtain ⟨v,elem,cost,pv,y,z⟩ := visit ⟨i,hi⟩ u h ix (by simpa only [show N-i=rem+1 by omega] using n)
      let w := evalBlock tick v
      obtain ⟨tstep, f⟩ := Physical.blockFrame tick v controls
      let u' := w.update ctl 1
      have ix' : u' 148=((i+1 : ℕ) : ℤ) := by
        simp [u',w,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,y,ix,one v pv]
      have n' : u' 149=(rem : ℤ) := by
        simp [u',w,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,z,n,one v pv]
      obtain ⟨last,tail,bill⟩ := ih (i+1) (by omega) u' (stable (f.update (by decide) 1) pv) ix' n'
      let each : Physical body u w := elem.seq tstep
      have ctrlCost := whileMore (r := (149 : R)) on each tail
      have bodyCost : count body u=c+2 := by
        rw [show body=.seq t (Layered.block tick) from rfl,seq elem tstep,cost,
          Executed.block tick v (by simp [tick,inc,dec,Named.Op.lower])]; rfl
      refine ⟨last,Physical.more on each tail,?_⟩
      rw [show loop=.whilePos (149 : R) body from rfl,ctrlCost,bodyCost,show count (.whilePos (149 : R) body) (w.update ctl 1)=_ from bill]
      rw [Nat.mul_succ]; omega
  let init : Ops := [.const 148 0,mov 149 187]
  let u := evalBlock init a
  have f : SameOutside controls a u := evalBlock_frame (by simp [controls,init,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have x := Physical.blockRun init a (by simp [init,mov,Named.Op.lower])
  obtain ⟨v,path,val⟩ := step N 0 (by simp) u (stable f pre)
    (by simp [u,init,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (by simp [u,init,mov,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,num,zero])
  change count (.seq (Layered.block init) loop) a=_
  rw [seq x path,Executed.block init a (by simp [init,mov,Named.Op.lower]),val]
  change 2+(3+_) = _; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
