import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick

/-! Fixed budgets for the prepared kernels. Each witness runs in the very
window fitted by its published budget, before the memory completion is given. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def FragmentIn (t : Text) (D : Finset ℕ) (P Q : Memory → Prop) (b : Budget) : Prop :=
  ∀ w, b.fits w → ∀ u, P u →
    ∃ v k, Steps w t u v k ∧ k ≤ b.steps ∧ SameOutside D u v ∧ Q v

theorem constStep {w : Window} {v : Memory} (r : R) (z : ℤ)
    (cap : 257 ≤ w.hi) (wide : bits z ≤ (w.env 0).width) :
    Steps w (op (.const r z)) v (v.update r.val z) 1 := by
  have addr := r.isLt.trans_le (by omega : 256 ≤ w.hi)
  have safe : safeOp w v ((Named.Op.const r z).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,addr,wide]
  simpa only [op,Named.Op.lower,bank,Named.Allocation.fin_address,Nat.zero_add,Op.eval] using
    Steps.atom (.const r z) (by simp [Named.Op.lower]) safe

namespace FragmentIn
variable {a t s : Text} {D E : Finset ℕ} {P Q S : Memory → Prop} {A B : Budget}

theorem widen (f : FragmentIn t D P Q A) (steps : A.steps ≤ B.steps)
    (top : A.top ≤ B.top) (width : A.width ≤ B.width) : FragmentIn t D P Q B := by
  intro w fit u hu
  obtain ⟨v,k,run,fee,hv⟩ := f w ⟨top.trans fit.1,width.trans fit.2⟩ u hu
  exact ⟨v,k,run,fee.trans steps,hv⟩

theorem weaken (f : FragmentIn t D P Q A) {P' Q' : Memory → Prop}
    (pre : ∀ u, P' u → P u) (post : ∀ v, Q v → Q' v) : FragmentIn t D P' Q' A := by
  intro w fit u hu
  obtain ⟨v,k,run,fee,fr,hv⟩ := f w fit u (pre _ hu)
  exact ⟨v,k,run,fee,fr,post _ hv⟩

theorem retain (f : FragmentIn t D P Q A) (sub : D ⊆ E)
    (post : ∀ u v, P u → SameOutside D u v → Q v → S v) : FragmentIn t E P S A := by
  intro w fit u hu
  obtain ⟨v,k,run,fee,fr,hv⟩ := f w fit u hu
  exact ⟨v,k,run,fee,fr.mono sub,post _ _ hu fr hv⟩

theorem retainInput {P' : Memory → Prop} (f : FragmentIn t D P Q A) (pre : ∀ u, P' u → P u)
    (post : ∀ u v, P' u → SameOutside D u v → Q v → S v) : FragmentIn t D P' S A :=
  (f.weaken pre (fun _ => id)).retain (Finset.Subset.refl _) post

theorem both (f : FragmentIn t D P Q A) (spec : SlideMemory.PhysicalRule t E P S) :
    FragmentIn t E P (fun v => Q v ∧ S v) A := by
  intro w fit u hu
  obtain ⟨v,k,run,fee,_,hv⟩ := f w fit u hu
  obtain ⟨v',ref,fr,out⟩ := spec u hu
  obtain rfl : v = v' := ref.memory run
  exact ⟨v,k,run,fee,fr,hv,out⟩

theorem skip (D : Finset ℕ) (P : Memory → Prop) : FragmentIn .skip D P P ⟨0,0,0⟩ :=
  fun w _ u hu => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,hu⟩

theorem seq (f : FragmentIn a D P Q A) (g : FragmentIn t D Q S B) :
    FragmentIn (.seq a t) D P S (A.join B) := by
  intro w fit u hu
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,k,run,hk,fr,hv⟩ := f w af u hu
  obtain ⟨z,j,rest,hj,gr,hz⟩ := g w bf v hv
  exact ⟨z,k+j,run.seq rest,Nat.add_le_add hk hj,fr.trans gr,hz⟩

theorem yes {r : R} {x : ℤ} (pos : 0 < x) (read : ∀ u, P u → u r.val = x)
    (f : FragmentIn a D P Q A) :
    FragmentIn (.ifPos r a t) D P Q ((Physical.control 1 x).join A) := by
  intro w fit u hu
  obtain ⟨⟨cap,wide⟩,af⟩ := Budget.fits_join.mp fit
  obtain ⟨v,k,run,fee,hv⟩ := f w af u hu
  rw [← read u hu] at pos wide
  exact ⟨v,_,Steps.ifTrue pos cap wide run,Nat.add_le_add_left fee 1,hv⟩

theorem no {r : R} {x : ℤ} (off : ¬ 0 < x) (read : ∀ u, P u → u r.val = x)
    (hc : ctl ∈ D) (stable : ∀ u, Q u → Q (u.update ctl 1)) (f : FragmentIn t D P Q A) :
    FragmentIn (.ifPos r a t) D P Q ((Physical.control 3 x).join A) := by
  intro w fit u hu
  obtain ⟨⟨cap,wide⟩,af⟩ := Budget.fits_join.mp fit
  obtain ⟨v,k,run,fee,fr,hv⟩ := f w af u hu
  rw [← read u hu] at off wide
  exact ⟨_,_,Steps.ifFalse off cap wide run,by change 1+k+2 ≤ 3+A.steps; omega,fr.update hc 1,stable _ hv⟩

/-- Branches spend the maximum of their individual step counts. -/
def maximum {ι : Type*} (choices : Finset ι) (b : ι → Budget) : Budget :=
  ⟨choices.sup (fun i => (b i).steps),choices.sup (fun i => (b i).top),choices.sup (fun i => (b i).width)⟩

end FragmentIn
end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
