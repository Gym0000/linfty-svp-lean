import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical
import LinftySVP.Layered.Proofs.C5.Slide

/-! Composition at a fixed input/chosen ledger, before the pricing window and
before any completion of the physical caller frame is chosen. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
open Algorithm Structured Kit ArrayKernel C5

def Fragment (t : Text) (area : Finset ℕ) (P Q : Memory → Prop) : Prop :=
  ∃ b : Budget, ∀ w, b.fits w → ∀ u, P u → ∃ v k,
    Steps w t u v k ∧ k ≤ b.steps ∧ SameOutside area u v ∧ Q v

namespace Fragment
variable {t a b : Text} {D : Finset ℕ} {P Q S : Memory → Prop}

theorem weaken (f : Fragment t D P Q) {P' Q'} (pre : ∀ u, P' u → P u) (post : ∀ v, Q v → Q' v) :
    Fragment t D P' Q' := by
  obtain ⟨bd,run⟩ := f
  refine ⟨bd,fun w fit u hu => ?_⟩
  obtain ⟨v,k,h,hk,fr,s⟩ := run w fit u (pre u hu)
  exact ⟨v,k,h,hk,fr,post v s⟩

theorem seq (f : Fragment a D P Q) (g : Fragment b D Q S) : Fragment (.seq a b) D P S := by
  obtain ⟨A,first⟩ := f
  obtain ⟨B,last⟩ := g
  refine ⟨A.join B,fun w fit u hu => ?_⟩
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,a,ai,fr,hv⟩ := first w af u hu
  obtain ⟨s,j,b,bj,fs,hs⟩ := last w bf v hv
  exact ⟨s,_,a.seq b,Nat.add_le_add ai bj,fr.trans fs,hs⟩

theorem straight (ops : Ops) (s : Store) (ready : Ready ops s)
    (det : ∀ o∈ops, ∀ i, o.lower bank 0≠.fairBit i)
    (known : ∀ m, P m → Represents s m)
    (effect : ∀ m, P m → SameOutside D m (evalBlock ops m) ∧ Q (evalBlock ops m)) :
    Fragment (block ops) D P Q := by
  let f := blockPath ops s ready
  refine ⟨f.budget,fun w fit u hu => ?_⟩
  obtain ⟨v,k,path,bd,_,_⟩ := f.run w u fit (known u hu)
  rw [(MV.Physical.blockRun ops u det).memory path] at path
  exact ⟨_,k,path,bd,effect u hu⟩

theorem yes {r : Fin 256} {x : ℤ} (pos : 0<x) (source : ∀ m, P m → m r.val=x)
    (f : Fragment a D P Q) : Fragment (.ifPos r a b) D P Q := by
  obtain ⟨A,run⟩ := f
  refine ⟨(MV.Physical.control 1 x).join A,fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
  obtain ⟨v,k,st,bd,fr,hv⟩ := run w rest m h
  have eq := source m h
  exact ⟨v,_,Steps.ifTrue (eq ▸ pos) cap (eq ▸ width) st,Nat.add_le_add_left bd 1,fr,hv⟩

theorem no {r : Fin 256} {x : ℤ} (off : ¬0<x) (source : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : Fragment b D P Q) : Fragment (.ifPos r a b) D P Q := by
  obtain ⟨B,run⟩ := f
  refine ⟨(MV.Physical.control 3 x).join B,fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
  obtain ⟨v,k,st,bd,fr,hv⟩ := run w rest m h
  have eq := source m h
  exact ⟨_,_,Steps.ifFalse (eq ▸ off) cap (eq ▸ width) st,by change 1+k+2≤3+B.steps; omega,
    fr.update hc 1,stable v hv⟩

theorem done {r : Fin 256} {x : ℤ} (off : ¬0<x) (source : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, P m → Q (m.update ctl 1)) :
    Fragment (.whilePos r t) D P Q := by
  refine ⟨MV.Physical.control 3 x,fun w fit m h => ?_⟩
  have eq := source m h
  exact ⟨_,_,Steps.whileDone (eq ▸ off) fit.1 (eq ▸ fit.2),le_rfl,(SameOutside.refl D m).update hc 1,stable m h⟩

theorem more {r : Fin 256} {x : ℤ} (pos : 0<x) (source : ∀ m, P m → m r.val=x)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : Fragment t D P Q) (g : Fragment (.whilePos r t) D Q S) : Fragment (.whilePos r t) D P S := by
  obtain ⟨A,first⟩ := f
  obtain ⟨B,last⟩ := g
  refine ⟨(MV.Physical.control 3 x).join (A.join B),fun w fit m h => ?_⟩
  obtain ⟨⟨cap,width⟩,both⟩ := Budget.fits_join.mp fit
  obtain ⟨af,bf⟩ := Budget.fits_join.mp both
  obtain ⟨u,i,st,bd,fr,hu⟩ := first w af m h
  obtain ⟨v,j,tt,td,fs,hv⟩ := last w bf _ (stable u hu)
  have eq := source m h
  exact ⟨_,_,Steps.whileMore (eq ▸ pos) cap (eq ▸ width) st tt,by change 1+i+2+j≤3+(A.steps+B.steps); omega,
    (fr.update hc 1).trans fs,hv⟩

end Fragment

structure Ledger where
  ops : ℕ
  calls : List Query
  peak : ℕ

def Ledger.afterRun {α} (s : Ledger) (r : Run α) : Ledger :=
  ⟨s.ops+r.localOps,s.calls++r.calls,max s.peak r.peak⟩

theorem Ledger.bind_eq {α β} (s : Ledger) (r : Run α) (f : α → Run β) :
    s.afterRun (r >>= f) = (s.afterRun r).afterRun (f r.out) := by
  simp [Ledger.afterRun,Bind.bind,Nat.add_assoc,List.append_assoc,max_assoc]

@[simp] theorem Ledger.pure_eq {α} (s : Ledger) (x : α) : s.afterRun (pure x) = s := by
  cases s; simp [Ledger.afterRun,Pure.pure,paid]

theorem work_bind {α β} (r : Run α) (f : α → Run β) : (r >>= f).work = r.work + (f r.out).work := by
  simp [Bind.bind,Run.work,List.map_append,List.sum_append]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSteps
