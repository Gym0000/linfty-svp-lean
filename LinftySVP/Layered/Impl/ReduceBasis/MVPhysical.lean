import LinftySVP.Layered.Impl.ReduceBasis.MVCode
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

/-! Total, deterministic executions used for symbolic correctness proofs.
A finite resource budget is selected before the pricing window. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

open private ArrayKernel.access_correct from LinftySVP.Layered.Impl.ReduceBasis.ArrayInstructions

def Physical (t : Text) (m u : Memory) : Prop :=
  ∃ b : Budget, ∀ w, b.fits w → ∃ k, Steps w t m u k ∧ k≤b.steps

namespace Physical

theorem skip (m : Memory) : Physical .skip m m :=
  ⟨⟨0,0,0⟩,fun w _ => ⟨0,Steps.skip w m,le_rfl⟩⟩

theorem memory {t m u v} (a : Physical t m u) {w k} (b : Steps w t m v k) : v=u := by
  obtain ⟨bd,run⟩ := a
  obtain ⟨_,p,_⟩ := run bd.window bd.fits_window
  exact uniqueMemory b p

theorem seq {a b m u v} (p : Physical a m u) (q : Physical b u v) : Physical (.seq a b) m v := by
  obtain ⟨A,p⟩ := p
  obtain ⟨B,q⟩ := q
  refine ⟨A.join B,?_⟩
  intro w fit
  obtain ⟨ha,hb⟩ := Budget.fits_join.mp fit
  obtain ⟨i,first,ib⟩ := p w ha
  obtain ⟨j,next,jb⟩ := q w hb
  exact ⟨_,first.seq next,Nat.add_le_add ib jb⟩

def control (n : ℕ) (z : ℤ) : Budget := ⟨n,257,bits z⟩

theorem yes {r : R} {a b : Text} {m u : Memory} (on : 0 < m r.val) (p : Physical a m u) :
    Physical (.ifPos r a b) m u := by
  obtain ⟨A,p⟩ := p
  refine ⟨(control 1 (m r.val)).join A,?_⟩
  intro w fit
  obtain ⟨h,g⟩ := Budget.fits_join.mp fit
  obtain ⟨k,path,bound⟩ := p w g
  exact ⟨_,Steps.ifTrue on h.1 h.2 path,Nat.add_le_add_left bound 1⟩

theorem no {r : R} {a b : Text} {m u : Memory} (off : ¬0 < m r.val) (p : Physical b m u) :
    Physical (.ifPos r a b) m (u.update ctl 1) := by
  obtain ⟨A,p⟩ := p
  refine ⟨(control 3 (m r.val)).join A,?_⟩
  intro w fit
  obtain ⟨h,g⟩ := Budget.fits_join.mp fit
  obtain ⟨k,path,bound⟩ := p w g
  exact ⟨_,Steps.ifFalse off h.1 h.2 path,by change 1+k+2≤3+A.steps; omega⟩

theorem stop {r : R} {a : Text} {m : Memory} (off : ¬0 < m r.val) : Physical (.whilePos r a) m (m.update ctl 1) :=
  ⟨control 3 _,fun _ h => ⟨_,Steps.whileDone off h.1 h.2,le_rfl⟩⟩

theorem more {r : R} {a : Text} {m u v : Memory} (on : 0 < m r.val) (first : Physical a m u)
    (rest : Physical (.whilePos r a) (u.update ctl 1) v) : Physical (.whilePos r a) m v := by
  obtain ⟨A,p⟩ := first
  obtain ⟨B,q⟩ := rest
  refine ⟨(control 3 (m r.val)).join (A.join B),?_⟩
  intro w fit
  obtain ⟨h,g⟩ := Budget.fits_join.mp fit
  obtain ⟨ha,hb⟩ := Budget.fits_join.mp g
  obtain ⟨k,st,hk⟩ := p w ha
  obtain ⟨j,tj,hj⟩ := q w hb
  exact ⟨_,Steps.whileMore on h.1 h.2 st tj,by change 1+k+2+j≤3+(A.steps+B.steps); omega⟩

private def full (m : Memory) : Store := fun i => some (m i)
theorem instruction (o : I) (m : Memory) (det : ∀ r, o.lower bank 0≠.fairBit r) :
    Physical (.atom o) m ((o.lower bank 0).eval m false) := by
  let s := full m
  have ok : (access s o).ready s := by intro i _; rfl
  have rep : Represents s m := fun i z h => Option.some.inj h
  let f := ArrayKernel.atom s o det ok
  refine ⟨f.budget,?_⟩
  intro w fit
  obtain ⟨v,k,st,bound,_,post⟩ := f.run w m fit rep
  have eq : v=(o.lower bank 0).eval m false := by
    obtain ⟨_,_,effect⟩ := ArrayKernel.access_correct o rep ok
    rw [effect]
    ext i
    exact post _ _ (by
      by_cases h : i=(access s o).dst <;>
        simp [after,Put,Function.update_apply,Finsupp.update_apply,h,s,full])
  exact ⟨k,eq ▸ st,bound⟩

theorem blockRun (os : Ops) (m : Memory) (cert : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r) :
    Physical (block os) m (evalBlock os m) := by
  induction os generalizing m with
  | nil => exact skip m
  | cons o os ih =>
    exact (instruction o m (cert o (by simp))).seq (ih _ (fun x hx => cert x (by simp [hx])))

/-- A deterministic block executes to its evaluator result and preserves all
addresses outside its declared writes. Closed instruction lists discharge both checks. -/
theorem blockFrame (os : Ops) (m : Memory) (D : Finset ℕ)
    (det : os.all (fun o => match o with | .fairBit _ => false | _ => true) = true := by rfl)
    (writes : writesIn D os m := by
      repeat' apply And.intro
      all_goals first | exact True.intro | exact of_decide_eq_true rfl) :
    Physical (block os) m (evalBlock os m) ∧ SameOutside D m (evalBlock os m) := by
  refine ⟨blockRun os m ?_, evalBlock_frame writes⟩
  intro o mem r
  have ok := List.all_eq_true.mp det o mem
  cases o <;> simp_all [Named.Op.lower]

theorem atomFrame (o : I) (m : Memory) (dst : ℕ)
    (addr : (o.lower bank 0).writeAddress m = dst := by rfl)
    (det : (match o with | .fairBit _ => false | _ => true) = true := by rfl) :
    Physical (op o) m ((o.lower bank 0).eval m false) ∧
      SameOutside {dst} m ((o.lower bank 0).eval m false) := by
  refine ⟨instruction o m ?_, evalBlock_frame (ops := [o]) ⟨by simpa using addr, trivial⟩⟩
  cases o <;> simp_all [Named.Op.lower]

theorem exists_result {t : Text} {m : Memory} (b : Budget) {P : Memory → Prop}
    (run : ∀ w, b.fits w → ∃ v k, Steps w t m v k ∧ k≤b.steps ∧ P v) :
    ∃ v, Physical t m v ∧ P v := by
  obtain ⟨v,_,sample,_,prop⟩ := run b.window b.fits_window
  refine ⟨v,⟨b,?_⟩,prop⟩
  intro w fit
  obtain ⟨u,k,same,bound,_⟩ := run w fit
  exact ⟨k,uniqueMemory same sample ▸ same,bound⟩

end Physical
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
