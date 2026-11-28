import LinftySVP.Layered.Impl.Merge.Scalar

/-! The three dynamic threshold searches exit on a signed comparison.
The natural rank is a proof index. Each back edge really tests the bank and
transfers through the compiler control cell. -/
namespace LinftySVP.Layered.Main.Impl.Merge.SearchLoop
open Algorithm Structured Kit
open Machine (Reg)

theorem increasing {w : Window} (r : Reg) (body : Text) (d : Finset ℕ) (unit target : ℕ)
    (I : ℕ → Memory → Prop) (bankOK : 256 < w.hi) (ctrl : ctl ∈ d)
    (test : ∀ i ≤ target, ∀ m, I i m → (0 < m r.val ↔ i < target) ∧ bits (m r.val) ≤ (w.env 0).width)
    (step : ∀ i < target, ∀ m, I i m → ∃ v k, Steps w body m v k ∧ k ≤ unit ∧
      SameOutside d m v ∧ I (i+1) (v.update ctl 1))
    (finish : ∀ m, I target m → I target (m.update ctl 1))
    (m : Memory) (i : ℕ) (le : i ≤ target) (start : I i m) :
    ∃ z k, Steps w (.whilePos r body) m z k ∧ k ≤ (unit+3)*(target-i)+3 ∧
      SameOutside d m z ∧ I target z := by
  have go (k : ℕ) : ∀ i, i+k = target → ∀ m, I i m →
      ∃ z j, Steps w (.whilePos r body) m z j ∧ j ≤ (unit+3)*k+3 ∧ SameOutside d m z ∧ I target z := by
    induction k with
    | zero =>
      rintro i eq x entry
      have same : i = target := by omega
      subst i
      have t := test target le_rfl x entry
      exact ⟨_,3,Steps.whileDone (m := x) (fun h => Nat.lt_irrefl _ (t.1.mp h)) bankOK t.2,by simp,
        (SameOutside.refl d x).update ctrl 1,finish x entry⟩
    | succ k ih =>
      intro i total x st
      have pre : i < target := by omega
      have t := test i pre.le x st
      obtain ⟨u,j,run,bnd,f,more⟩ := step i pre x st
      obtain ⟨z,l,rest,lc,fr,out⟩ := ih (i+1) (by omega) (u.update ctl 1) more
      exact ⟨_,_,Steps.whileMore (t.1.mpr pre) bankOK t.2 run rest,by rw [Nat.mul_succ]; omega,
        (f.update ctrl 1).trans fr,out⟩
  exact go (target-i) i (by omega) m start

end LinftySVP.Layered.Main.Impl.Merge.SearchLoop
