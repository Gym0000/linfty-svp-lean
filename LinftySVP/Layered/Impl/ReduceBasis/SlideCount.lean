import LinftySVP.Layered.Impl.ReduceBasis.SlidePaid
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor

/-! Counted RAM traversals with an arbitrary physical payload, including
partially written compact arrays. Both the budget and frame cover all completions. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCount
open Algorithm Structured Kit ArrayKernel SlideSteps

def scratch (c : Counter) : Finset ℕ := {c.index.reg.val,c.left.reg.val,130,ctl}
def head (c : Counter) (n i : ℕ) (u : Memory) :=
  u c.index.reg.val=(i : ℤ) ∧ u c.left.reg.val=((n-i : ℕ) : ℤ)

theorem paid (c : Counter) (n cost : ℕ) (D : Finset ℕ) (t : Text) (P : ℕ → Memory → Prop)
    (sub : scratch c ⊆ D)
    (dim : ∀ i u, P i u → u c.length.reg.val=(n : ℤ))
    (stable : ∀ i {u v}, SameOutside (scratch c) u v → P i u → P i v)
    (step : ∀ i : Fin n, Paid t D (fun m => P i.val m ∧ head c n i.val m)
      (fun m => P (i.val+1) m ∧ m c.index.reg.val=(i.val : ℤ)) cost) :
    Paid (c.code t) D (P 0) (P n) (5+(cost+6)*n) := by
  let S := scratch c
  have di := (not_congr (Port.reg_inj (a := c.length) (b := c.index))).mpr c.li
  have il := (not_congr (Port.reg_inj (a := c.index) (b := c.left))).mpr c.ir
  have hi (p : Port) : p.reg.val≠130 := by have := p.high; omega
  have ctlFree (p : Port) : p.reg.val≠ctl := by have := p.reg.isLt; change _≠256; omega
  have hc : ctl∈D := sub (by simp [scratch])
  let I (j : ℕ) (m : Memory) := P j m ∧ head c n j m
  have clear (j : ℕ) (u : Memory) (h : I j u) : I j (u.update ctl 1) := by
    refine ⟨stable j ((SameOutside.refl S u).update (by simp [S,scratch]) 1) h.1,?_,?_⟩
    · simpa [Finsupp.update_apply,ctlFree] using h.2.1
    · simpa [Finsupp.update_apply,ctlFree] using h.2.2
  have init : SlideSteps.Fragment (block c.start) D (P 0) (I 0) := by
    apply Fragment.uniformBlock (det := by simp [Counter.start,Named.Op.lower])
    · intro m v hm hv
      simp [Counter.start,blockBudget,atomBudget,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
        operands,Finsupp.update_apply,di,dim 0 m hm,dim 0 v hv]
    · intro m hm
      have f : SameOutside S m (evalBlock c.start m) := by
        apply evalBlock_frame; simp [Counter.start,writesIn,Named.Op.lower,bank,Op.writeAddress,S,scratch]
      exact ⟨f.mono sub,stable 0 f hm,by simp [Counter.start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,il],
        by simp [Counter.start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,di,dim 0 m hm]⟩
  have tick (j : Fin n) : SlideSteps.Fragment (block c.tick) D
      (fun m => P (j.val+1) m ∧ m c.index.reg.val=(j.val : ℤ)) (I (j.val+1)) := by
    apply Fragment.uniformBlock (det := by simp [Counter.tick,Named.Op.lower])
    · intro m v hm hv
      simp [Counter.tick,blockBudget,atomBudget,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
        operands,Finsupp.update_apply,hi,di,dim _ m hm.1,dim _ v hv.1,hm.2,hv.2]
    · intro m hm
      have f : SameOutside S m (evalBlock c.tick m) := by
        apply evalBlock_frame; simp [Counter.tick,writesIn,Named.Op.lower,bank,Op.writeAddress,S,scratch]
      refine ⟨f.mono sub,stable _ f hm.1,?_,?_⟩
      · simp [Counter.tick,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,il,hi,hm.2]
      · simp [Counter.tick,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,di,hi,hm.2,dim _ m hm.1]
  let loop := Named.Stmt.whilePos c.left.reg (.seq t (block c.tick))
  have initPaid := Paid.block init (by simp [Counter.start,Named.Op.lower])
  have tickPaid (j : Fin n) := Paid.block (tick j) (by simp [Counter.tick,Named.Op.lower])
  have go (rem j : ℕ) (eq : j+rem=n) : Paid loop D (I j) (P n) (3+(cost+6)*rem) := by
    induction rem generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      simp only [Nat.mul_zero,Nat.add_zero]
      apply Paid.done (x := 0) (by decide) (fun m h => by simpa using h.2.2) hc
      exact fun u h => (clear _ u h).1
    | succ rem ih =>
      have jn : j<n := by omega
      have f := (step ⟨j,jn⟩).seq (tickPaid ⟨j,jn⟩)
      have paidStep := Paid.more (x := ((n-j : ℕ) : ℤ)) (by omega) (fun _ h => h.2.2) hc (clear _) f
        (ih (j+1) (by omega))
      apply paidStep.widen (fun _ => id) (fun _ => id)
      simp [Counter.tick,Nat.mul_succ]; omega
  apply (initPaid.seq (go n 0 (by simp))).widen (fun _ => id) (fun _ => id)
  simp [Counter.start]; omega

theorem run (c : Counter) (n : ℕ) (D : Finset ℕ) (t : Text) (P : ℕ → Memory → Prop)
    (sub : scratch c ⊆ D)
    (dim : ∀ i u, P i u → u c.length.reg.val=(n : ℤ))
    (stable : ∀ i {u v}, SameOutside (scratch c) u v → P i u → P i v)
    (step : ∀ i : Fin n, SlideSteps.Fragment t D (fun m => P i.val m ∧ head c n i.val m)
      (fun m => P (i.val+1) m ∧ m c.index.reg.val=(i.val : ℤ))) :
    SlideSteps.Fragment (c.code t) D (P 0) (P n) := by
  obtain ⟨cost,h⟩ := Fragment.uniformPaid step
  exact (paid c n cost D t P sub dim stable h).fragment

theorem retain {t D P Q} (f : SlideSteps.Fragment t D P Q) {E : Finset ℕ} {S : Memory → Prop}
    (inc : D⊆E) (post : ∀ m v, P m → SameOutside D m v → Q v → S v) : SlideSteps.Fragment t E P S := by
  obtain ⟨b,run⟩ := f
  refine ⟨b,fun w fit m hm => ?_⟩
  obtain ⟨v,k,st,bd,fr,hv⟩ := run w fit m hm
  exact ⟨v,k,st,bd,fr.mono inc,post m v hm fr hv⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCount
