import LinftySVP.Layered.Impl.ReduceBasis.MVWalkBody

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

/-- The unit in the model is charged only on reaching the exhausted recursive
call. An early exit takes its own branch before this fragment. -/
def countFee (r : R) := [op (dec r),Named.Stmt.ifPos r .skip (op (inc ledger))]
theorem countFee_path (r : R) (k : ℕ) (m : Memory) (ops pk : ℕ) (high : 46<r.val)
    (nr : r.val≠ledger.val) (np : r.val≠peak.val) (old : m r.val=((k+1 : ℕ) : ℤ))
    (oneV : m 45=1) (cash : Ledger m ops pk) :
    ∃ b, Physical (seqs (countFee r)) m b ∧ SameOutside {r.val,ledger.val,ctl} m b ∧
      b r.val=(k : ℤ) ∧ Ledger b (ops+Walk.lastFee k) pk := by
  let a := m.update r.val (k : ℤ)
  have tick : Physical (op (dec r)) m a := by
    simpa [a,op,dec,one,Named.Op.lower,bank,Op.eval,old,oneV] using Physical.instruction (dec r) m (by simp [dec,Named.Op.lower])
  have ma : SameOutside {r.val} m a := (SameOutside.refl _ _).update (Finset.mem_singleton_self _) _
  have ca := cash.keep ma (by simpa using Ne.symm nr) (by simpa using Ne.symm np)
  let D : Finset ℕ := {r.val,ledger.val,ctl}
  have mr : ({r.val} : Finset ℕ)⊆D := by simp [D]
  cases k with
  | zero =>
    let add := inc ledger
    let u := (add.lower bank 0).eval a false
    have bill := Physical.instruction add a (by simp [add,inc,Named.Op.lower])
    have branch := Physical.no (r := r) (a := (.skip : Text)) (by simp [a]) bill
    have fr : SameOutside D m (u.update ctl 1) :=
      ((ma.mono mr).update (by simp [D] : ledger.val∈D) _).update (by simp [D]) 1
    have rz : r.val≠ctl := by have := r.isLt; change _≠256; omega
    have neq : r.val≠216 := nr
    have ar : a 216=(ops : ℤ) := ca.1
    have av : a 45=1 := (ma 45 (by simp; omega)).trans oneV
    refine ⟨_,tick.seq (branch.seq (Physical.skip _)),fr,?_,?_,?_⟩
    · simp [a,u,add,ledger,inc,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rz,neq]
    · simp [u,add,inc,ledger,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,ar,av,Walk.lastFee]
    · simpa [u,add,inc,ledger,peak,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl] using ca.2
  | succ k =>
    have on : 0 < a r.val := by simp [a]
    exact ⟨_,tick.seq ((Physical.yes (r := r) (b := op (inc ledger)) on (Physical.skip a)).seq (Physical.skip _)),
      ma.mono mr,by simp [a],by simpa [Walk.lastFee] using ca⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
