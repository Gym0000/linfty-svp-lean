import LinftySVP.Layered.Impl.ReduceBasis.KernCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeasuredTimes
import LinftySVP.Layered.Impl.ReduceBasis.SlideLink

/-! Public-window composition and the MV counted loop used by the C5 query
wrapper. Every controller operand is checked in the caller's window. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- Use the precise frame and postcondition of the same deterministic run. -/
theorem fillResultP {w t D E P Q R f} (run : PFrag w t D P Q f)
    (spec : SlideMemory.PhysicalRule t E P R) : PFrag w t E P R f := by
  intro u h
  obtain ⟨v,k,st,bd,_,_⟩ := run u h
  obtain ⟨v',actual,fr,out⟩ := spec u h
  obtain rfl : v=v' := actual.memory st
  exact ⟨_,k,st,bd,fr,out⟩

/-- An existing paid execution bounds the count of this public execution. -/
theorem fillFeeP {w t D E P Q R f g} (run : PFrag w t D P Q f)
    (paid : Paid t E P R g) : PFrag w t D P Q g := by
  obtain ⟨b,other⟩ := paid
  intro u h
  obtain ⟨v,k,st,_,fr,out⟩ := run u h
  obtain ⟨_,k',st',bd,_,_⟩ := other b.window b.fits_window u h
  exact ⟨v,k,st,(SlideFuel.count_unique st st').le.trans bd,fr,out⟩

theorem fillBlockP {w D P Q} (ops : Ops) (safe : ∀ u, P u → safeBlock w ops u)
    (spec : SlideMemory.PhysicalRule (Layered.block ops) D P Q) :
    PFrag w (Layered.block ops) D P Q ops.length := by
  intro u h
  have st := Steps.block ops (safe u h)
  obtain ⟨v,path,fr,out⟩ := spec u h
  have eq := path.memory st
  exact ⟨_,ops.length,st,le_rfl,eq ▸ fr,eq ▸ out⟩

/-- MV's two-cursor loop, including the actual control-cell transfers. -/
theorem fillTimesP (w : Window) (i k len : R) (body : Text) (n fee : ℕ)
    (I : ℕ → Memory → Prop) (W : Finset ℕ) (high : 256<w.hi) (nb : n<w.hi)
    (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, PFrag w body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1)
      (I (j.val+1)) fee) :
    PFrag w (MV.times i k len body) (cursors i k ∪ W)
      (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) (I n) (SlideMeasure.cost n fee) := by
  let C := cursors i k
  let D := C∪W
  let H (j rem : ℕ) (u : Memory) := I j u ∧ u i.val=(j : ℤ) ∧ u k.val=(rem : ℤ) ∧ u 45=1
  let start : Ops := [.const i 0,mov k len]
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (Layered.block tick))
  have hc : ctl∈C := by simp [C,cursors]
  have oneFree : 45∉C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have nc (r : R) : r.val≠ctl := by have := r.isLt; change _≠256; omega
  have ir := i.isLt; have kr := k.isLt; have lr := len.isLt
  have clear (j rem) (u) (h : H j rem u) : H j rem (u.update ctl 1) :=
    ⟨stable _ ((SameOutside.refl C u).update hc 1) h.1,
      by simpa [Finsupp.update_apply,nc] using h.2.1,
      by simpa [Finsupp.update_apply,nc] using h.2.2.1,
      by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2.2.2⟩
  have init : PFrag w (Layered.block start) D
      (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) (H 0 n) 2 := by
    intro u h
    have fr : SameOutside C u (evalBlock start u) := evalBlock_frame (by
      simp [C,start,mov,cursors,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨_,2,Steps.block start ?_,le_rfl,fr.mono Finset.subset_union_left,stable _ fr h.1,?_,?_,
      (fr 45 oneFree).trans h.2.2.2⟩
    · simp [start,mov,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,Ne.symm il,show 44≠i.val by omega,h.2.1,h.2.2.1]
      window_close
    all_goals simp [start,mov,zero,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
      ik,Ne.symm il,show 44≠i.val by omega,h.2.1,h.2.2.1]
  have go (rem j : ℕ) (eq : j+rem=n) : PFrag w loop D (H j rem) (I n) (3+(5+fee)*rem) := by
    induction rem generalizing j with
    | zero =>
      have je : j=n := by omega
      subst j
      simpa using Kern.donePF (w := w) (body := .seq body (Layered.block tick)) (x := 0) (by decide)
        (fun _ (h : H n 0 _) => h.2.2.1) (by exact high)
        (by change (0:ℤ).natAbs.size ≤ _; simp) (Finset.mem_union_left _ hc)
        (fun u h => (clear n 0 u h).1)
    | succ rem ih =>
      have jn : j<n := by omega
      let K (u : Memory) := I (j+1) u ∧ u i.val=(j : ℤ) ∧ u k.val=((rem+1 : ℕ) : ℤ) ∧ u 45=1
      have one : PFrag w body D (H j (rem+1)) K fee := by
        apply (step ⟨j,jn⟩).weaken
        · intro u h; exact ⟨h.1,h.2.1,by simpa only [show n-j=rem+1 by omega] using h.2.2.1,h.2.2.2⟩
        · intro u v h fr out
          exact ⟨out,(fr _ fi).trans h.2.1,(fr _ fk).trans h.2.2.1,(fr _ fo).trans h.2.2.2⟩
        · exact Finset.subset_union_right
        · exact le_rfl
      have next : PFrag w (Layered.block tick) D K (H (j+1) rem) 2 := by
        intro u h
        have fr : SameOutside C u (evalBlock tick u) := evalBlock_frame (by
          simp [C,tick,inc,dec,cursors,writesIn,Named.Op.lower,bank,Op.writeAddress])
        refine ⟨_,2,Steps.block tick ?_,le_rfl,fr.mono Finset.subset_union_left,
          stable _ fr h.1,?_,?_,(fr _ oneFree).trans h.2.2.2⟩
        · simp [tick,inc,dec,MV.one,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,memoryAddresses,
            operands,Op.eval,Finsupp.update_apply,Ne.symm ik,show 45≠i.val by omega,h.2.1,h.2.2.1,h.2.2.2]
          window_close
        all_goals simp [tick,inc,dec,MV.one,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
          ik,Ne.symm ik,show 45≠i.val by omega,h.2.1,h.2.2.1,h.2.2.2]
      apply (Kern.morePF (x := ((rem+1 : ℕ) : ℤ)) (by positivity)
        (fun _ (h : H j (rem+1) _) => h.2.2.1) high (bitsBelow (by omega))
        (Finset.mem_union_left _ hc) (clear (j+1) rem) (one.seq next) (ih (j+1) (by omega))).fee
      rw [Nat.mul_succ]; omega
  exact (init.seq (go n 0 (by simp))).fee (by simp [SlideMeasure.cost]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
