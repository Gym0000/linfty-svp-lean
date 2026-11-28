import LinftySVP.Layered.Impl.ReduceBasis.SlideStraight
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelCost

/-! A separate model-unit allowance on the actual instruction count. The
budget carrying data addresses and word widths may be chosen conservatively. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
open Algorithm Structured Kit ArrayKernel

def Paid (t : Text) (D : Finset ℕ) (P Q : Memory → Prop) (fee : ℕ) :=
  ∃ b : Budget, ∀ w, b.fits w → ∀ u, P u → ∃ v k, Steps w t u v k ∧ k≤fee ∧ SameOutside D u v ∧ Q v

namespace Paid
variable {a b t : Text} {D : Finset ℕ} {P Q S : Memory → Prop} {c d : ℕ}

theorem widen (f : Paid t D P Q c) {P' Q' c'} (pre : ∀ m, P' m → P m) (post : ∀ m, Q m → Q' m)
    (le : c≤c') : Paid t D P' Q' c' := by
  obtain ⟨bound,run⟩ := f
  refine ⟨bound,fun w fit m h => ?_⟩
  obtain ⟨u,k,st,bd,fr,out⟩ := run w fit m (pre m h)
  exact ⟨u,k,st,bd.trans le,fr,post u out⟩

theorem seq (f : Paid a D P Q c) (g : Paid b D Q S d) : Paid (.seq a b) D P S (c+d) := by
  obtain ⟨A,x⟩ := f
  obtain ⟨B,y⟩ := g
  refine ⟨A.join B,fun w fit m h => ?_⟩
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨u,i,s,bd,f,hu⟩ := x w af m h
  obtain ⟨v,j,t,be,g,hv⟩ := y w bf u hu
  exact ⟨v,_,s.seq t,Nat.add_le_add bd be,f.trans g,hv⟩

theorem block {os : Ops} (f : Fragment (Layered.block os) D P Q)
    (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r) : Paid (Layered.block os) D P Q os.length := by
  obtain ⟨bound,run⟩ := f
  refine ⟨bound,fun w fit m h => ?_⟩
  obtain ⟨v,j,st,_,fr,out⟩ := run w fit m h
  let b := blockBudget os m
  have exactStep := Steps.block os (safeOfFit os m det b.window b.fits_window)
  exact ⟨v,j,st,(SlideFuel.count_unique st exactStep).le,fr,out⟩

theorem yes {r : Fin 256} {x : ℤ} (pos : 0<x) (guard : ∀ m, P m → m r.val=x)
    (f : Paid a D P Q c) : Paid (.ifPos r a b) D P Q (1+c) := by
  obtain ⟨A,run⟩ := f
  refine ⟨(MV.Physical.control 1 x).join A,fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,st,bd,fr,q⟩ := run w rest m h
  have eq := guard m h
  exact ⟨v,_,Steps.ifTrue (eq ▸ pos) cap (eq ▸ width) st,Nat.add_le_add_left bd _,fr,q⟩

theorem no {r : Fin 256} {x : ℤ} (off : ¬0<x) (guard : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : Paid b D P Q c) : Paid (.ifPos r a b) D P Q (3+c) := by
  obtain ⟨A,run⟩ := f
  refine ⟨(MV.Physical.control 3 x).join A,fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,st,bd,fr,q⟩ := run w rest m h
  have eq := guard m h
  exact ⟨_,_,Steps.ifFalse (eq ▸ off) cap (eq ▸ width) st,by omega,fr.update hc 1,stable v q⟩

theorem done {r : Fin 256} {x : ℤ} (off : ¬0<x) (guard : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, P m → Q (m.update ctl 1)) : Paid (.whilePos r t) D P Q 3 := by
  refine ⟨MV.Physical.control 3 x,fun w fit m h => ?_⟩
  have eq := guard m h
  exact ⟨_,_,Steps.whileDone (eq ▸ off) fit.1 (eq ▸ fit.2),le_rfl,(SameOutside.refl D m).update hc 1,stable m h⟩

theorem more {r : Fin 256} {x : ℤ} (pos : 0<x) (guard : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : Paid t D P Q c) (g : Paid (.whilePos r t) D Q S d) : Paid (.whilePos r t) D P S (3+c+d) := by
  obtain ⟨A,first⟩ := f
  obtain ⟨B,last⟩ := g
  refine ⟨(MV.Physical.control 3 x).join (A.join B),fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,both⟩ := Budget.fits_join.mp fit
  obtain ⟨af,bf⟩ := Budget.fits_join.mp both
  obtain ⟨u,i,st,bd,fr,hu⟩ := first w af m h
  obtain ⟨v,j,tt,td,fs,hv⟩ := last w bf _ (stable u hu)
  have eq := guard m h
  exact ⟨_,_,Steps.whileMore (eq ▸ pos) cap (eq ▸ width) st tt,by omega,(fr.update hc 1).trans fs,hv⟩

/-- Park arbitrary untouched words while accumulating the actual charge. -/
theorem keep (f : Paid t D P Q c) {E : Finset ℕ} {P' Q' : Memory → Prop}
    (inc : D⊆E) (input : ∀ u, P' u → P u) (post : ∀ u v, P' u → SameOutside D u v → Q v → Q' v) :
    Paid t E P' Q' c := by
  obtain ⟨b,run⟩ := f
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,le,fr,q⟩ := run w fit u (input u h)
  exact ⟨v,k,st,le,fr.mono inc,post u v h fr q⟩

/-- The charge observed on one run of the text also bounds a more precise description of it. -/
theorem result {E : Finset ℕ} {R : Memory → Prop} (f : Paid t D P Q c) (precise : Fragment t E P R) : Paid t E P R c := by
  obtain ⟨b,go⟩ := f
  obtain ⟨b',run⟩ := precise
  refine ⟨b',fun w fit u h => ?_⟩
  obtain ⟨v,k,st,_,fr,q⟩ := run w fit u h
  obtain ⟨_,_,st',bd,_,_⟩ := go b.window b.fits_window u h
  exact ⟨v,k,st,(SlideFuel.count_unique st st').le.trans bd,fr,q⟩

theorem fragment (f : Paid t D P Q c) : Fragment t D P Q := by
  obtain ⟨b,run⟩ := f
  exact ⟨⟨c,b.top,b.width⟩,run⟩

end Paid

theorem Fragment.paid {t D P Q} (f : Fragment t D P Q) : ∃ c, Paid t D P Q c := by
  obtain ⟨b,run⟩ := f
  exact ⟨b.steps,b,run⟩

/-- Finitely many fragments of one text share a single fee. -/
theorem Fragment.uniformPaid {ι : Type} [Fintype ι] {t D} {P Q : ι → Memory → Prop}
    (f : ∀ i, Fragment t D (P i) (Q i)) : ∃ c, ∀ i, Paid t D (P i) (Q i) c := by
  choose fee h using fun i => (f i).paid
  exact ⟨Finset.univ.sup fee,fun i => (h i).widen (fun _ => id) (fun _ => id) (Finset.le_sup (Finset.mem_univ i))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
