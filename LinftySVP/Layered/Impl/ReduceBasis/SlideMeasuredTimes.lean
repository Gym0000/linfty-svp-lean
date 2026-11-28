import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallDense
import LinftySVP.Layered.Impl.ReduceBasis.MVCounted

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMeasure
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def cost (n fee : ℕ) := 5+(5+fee)*n

/-- MV's counted controller uses a separate initial copy, two ticks and
three guard/transfer instructions per iteration. -/
theorem timesPaid (i k len : R) (body : Text) (n fee : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, Paid body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1)) fee) :
    Paid (MV.times i k len body) (cursors i k ∪ W) (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1)
      (I n) (cost n fee) := by
  let C := cursors i k
  let D := C∪W
  let H (j rem : ℕ) (u : Memory) := I j u ∧ u i.val=(j : ℤ) ∧ u k.val=(rem : ℤ) ∧ u 45=1
  let start : Ops := [.const i 0,mov k len]
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (Layered.block tick))
  have ctlC : ctl∈C := by simp [C,cursors]
  have hc : ctl∈D := Finset.mem_union_left _ ctlC
  have oneFree : 45∉C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have nctl (r : R) : r.val≠ctl := by have := r.isLt; change _≠256; omega
  have clear (j rem) (u) (h : H j rem u) : H j rem (u.update ctl 1) :=
    ⟨stable _ ((SameOutside.refl C u).update ctlC 1) h.1,by simpa [Finsupp.update_apply,nctl] using h.2.1,
      by simpa [Finsupp.update_apply,nctl] using h.2.2.1,by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2.2.2⟩
  let P (u : Memory) := I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1
  have init : SlideSteps.Fragment (Layered.block start) D P (H 0 n) := by
    apply Fragment.uniformBlock (det := by simp [start,mov,Named.Op.lower])
    · intro u v a b
      simp [start,mov,zero,blockBudget,atomBudget,Op.instruction,Named.Op.lower,bank,memoryAddresses,operands,Op.eval,
        Finsupp.update_apply,Ne.symm il,show 44≠i.val by omega,a.2.1,a.2.2.1,b.2.1,b.2.2.1]
    · intro u a
      have fr : SameOutside C u (evalBlock start u) := evalBlock_frame (by
        simp [C,start,mov,cursors,writesIn,Op.writeAddress,Named.Op.lower,bank])
      refine ⟨fr.mono Finset.subset_union_left,stable _ fr a.1,?_,?_,(fr 45 oneFree).trans a.2.2.2⟩
      all_goals simp [start,mov,zero,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
        ik,Ne.symm il,show 44≠i.val by omega,a.2.1,a.2.2.1]
  have go (rem j : ℕ) (eq : j+rem=n) : Paid loop D (H j rem) (I n) (3+(5+fee)*rem) := by
    induction rem generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      simp only [Nat.mul_zero,Nat.add_zero]
      exact Paid.done (x := 0) (by decide) (fun _ h => h.2.2.1) hc (fun u h => (clear _ 0 u h).1)
    | succ rem ih =>
      let K (u : Memory) := I (j+1) u ∧ u i.val=(j : ℤ) ∧ u k.val=((rem+1 : ℕ) : ℤ) ∧ u 45=1
      have one : Paid body D (H j (rem+1)) K fee := by
        apply SlideInstall.keepPaid (step ⟨j,(by omega)⟩) Finset.subset_union_right
        · intro u h; exact ⟨h.1,h.2.1,by simpa only [show n-j=rem+1 by omega] using h.2.2.1,h.2.2.2⟩
        · intro u v h fr result
          exact ⟨result,(fr _ fi).trans h.2.1,(fr _ fk).trans h.2.2.1,(fr _ fo).trans h.2.2.2⟩
      have next : SlideSteps.Fragment (Layered.block tick) D K (H (j+1) rem) := by
        apply Fragment.uniformBlock (det := by simp [tick,inc,dec,Named.Op.lower])
        · intro u v a b
          simp [tick,inc,dec,MV.one,blockBudget,atomBudget,Op.instruction,Named.Op.lower,bank,memoryAddresses,
            operands,Op.eval,Finsupp.update_apply,Ne.symm ik,show 45≠i.val by omega,
            a.2.1,a.2.2.1,a.2.2.2,b.2.1,b.2.2.1,b.2.2.2]
        · intro u a
          have fr : SameOutside C u (evalBlock tick u) := evalBlock_frame (by simp [C,tick,inc,dec,cursors,writesIn,Op.writeAddress,Named.Op.lower,bank])
          refine ⟨fr.mono Finset.subset_union_left,stable _ fr a.1,?_,?_,(fr _ oneFree).trans a.2.2.2⟩
          all_goals simp [tick,inc,dec,MV.one,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,ik,Ne.symm ik,
            show 45≠i.val by omega,a.2.1,a.2.2.1,a.2.2.2]
      have ticked := one.seq (Paid.block next (by simp [tick,inc,dec,Named.Op.lower]))
      have joined := Paid.more (x := ((rem+1 : ℕ) : ℤ)) (by positivity) (fun u (h : H j (rem+1) u) => h.2.2.1) hc
        (clear (j+1) rem) ticked (ih (j+1) (by omega))
      exact joined.widen (fun _ => id) (fun _ => id) (by simp [tick,Nat.mul_succ]; omega)
  have paid := (Paid.block init (by simp [start,mov,Named.Op.lower])).seq (go n 0 (by simp))
  exact paid.widen (fun _ => id) (fun _ => id) (by simp [start,cost]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMeasure
