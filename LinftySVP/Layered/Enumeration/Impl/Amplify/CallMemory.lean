import LinftySVP.Layered.Enumeration.Impl.Amplify.CallFrame
import LinftySVP.Layered.Impl.Amplify.Stage

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Leaf
open Main.Impl.Calls (Owned owned_domain owned_keep)

theorem owns_local {a : Input} {w : Window} {xs : List ℤ} {levels : ℕ} {m : Memory} {F : HProp}
    (h : holds (localPre w a levels xs ∗ F) m) : holds (Owned w ∗ F) m :=
  replaceSlice h (fun _ h => packet_domain h.2) (SameOutside.refl _ m) ⟨m,rfl⟩

private theorem exchange (P Q R : HProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by
  rw [sep_assoc,sep_comm Q R,← sep_assoc]

private theorem staged_add_side {w c : Window} {P B J : HProp} :
    staged w c (P ∗ B) ∗ J ⊢ₕ staged w c ((P ∗ J) ∗ B) := by
  intro h hh
  obtain ⟨l, r,⟨cur,zero,base,inside⟩,hj,apart,rfl⟩ := hh
  have r0 : r 0 = none := (apart 0).resolve_left (by simp [base])
  have update_h : Function.update (fun i => (l i).or (r i)) 0 (some (c.ptr : ℤ)) =
      fun i => (Function.update l 0 (some (c.ptr : ℤ)) i).or (r i) := by
    funext i
    by_cases e : i = 0 <;> simp [e,r0,Function.update_of_ne]
  have sep' : ((P ∗ B) ∗ J) (fun i => (Function.update l 0 (some (c.ptr : ℤ)) i).or (r i)) :=
    ⟨_,r,inside,hj,fun i => by
      by_cases hi : i = 0
      · exact Or.inr (hi.symm ▸ r0)
      · simpa only [Function.update_of_ne hi] using apart i,rfl⟩
  refine ⟨by simp [cur],by simp [zero],by simp [base],?_⟩
  rw [update_h,← exchange]
  exact sep'

theorem stage_owned {a : Input} {w : Window} {parent saved xs : List ℤ}
    {m : Memory} {levels : ℕ} {J F : HProp}
    (alloc : holds ((Owned w ∗ J) ∗ F) m)
    (base : m 0 = w.ptr)
    (cur : m 7 = (childWindow w parent.length saved.length).ptr) (zero : m 8 = 0)
    (kept : Copy.Stored m w.ptr ((parent.length : ℤ)::parent))
    (spill : Copy.Stored m (w.ptr+parent.length+1) saved)
    (link : m ((childWindow w parent.length saved.length).ptr-1) = w.ptr)
    (child : PacketData (childWindow w parent.length saved.length) xs
      (m.update 0 (childWindow w parent.length saved.length).ptr))
    (size : sized (childWindow w parent.length saved.length) a levels xs) :
    let c := childWindow w parent.length saved.length
    holds (staged w c ((localPre c a levels xs ∗ J) ∗ Image.callFrame w c parent saved) ∗ F) m := by
  let c := childWindow w parent.length saved.length
  rw [sep_assoc] at alloc
  have st : holds (staged w c (localPre c a levels xs ∗ Image.callFrame w c parent saved) ∗ (J ∗ F)) m :=
    replaceSlice alloc (fun _ => owned_domain) (SameOutside.refl _ m)
      (staged_slice base cur zero kept spill link child size)
  rw [← sep_assoc] at st
  exact holds_mono (sep_mono staged_add_side entails_refl) st

structure Returned (p : Prices) (a : Input) (w : Window) (parent saved : List ℤ)
    (J F : HProp) (m : Memory) : Prop where
  owned : holds (Owned w ∗ (J ∗ F)) m
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  parentData : Copy.Stored m w.ptr ((parent.length : ℤ)::parent)
  spillData : Copy.Stored m (w.ptr+parent.length+1) saved

theorem resumed_memory {i : Main.Site} {p : Prices} {a : Input} {w : Window}
    {parent saved xs : List ℤ} {J F : HProp} {m : Memory}
    (h : let c := childWindow w parent.length saved.length
      holds (resumed i w c ((packet c xs ∗ J) ∗ Image.callFrame w c parent saved) ∗ F) m) :
    Returned p a w parent saved J F m := by
  let c := childWindow w parent.length saved.length
  let R := Image.callFrame w c parent saved
  let u := m.update 0 c.ptr
  have parts : holds (((packet c xs ∗ J) ∗ R) ∗ F) u :=
    holds_write h (fun _ hr => ⟨⟨_,hr.1.1⟩,hr.1.2⟩)
  have parentFrame := holds_right (holds_left parts)
  have pc := packetData (holds_left (holds_left (holds_left parts)))
  have croom : c.ptr+xs.length+1 ≤ w.hi := pc.room
  have cFits : c.ptr ≤ w.hi := by omega
  have geom := child_split cFits (w := w) (parent := parent.length) (saved := saved.length)
  have dom : ∀ h, (packet c xs ∗ R) h → HasDomain h (footprint w) := by
    intro h hc
    rw [← geom.1]
    exact sep_domain (fun _ => packet_domain) (fun _ => callFrame_domain _ _ _) hc
  rw [exchange (packet c xs) J R,sep_assoc] at parts
  have all : holds (Owned w ∗ (J ∗ F)) u :=
    replaceSlice parts dom (SameOutside.refl _ u) ⟨u,rfl⟩
  have same : SameOutside (footprint w) u m := by
    intro i hi
    have h0 : i ≠ 0 := by intro e; subst i; exact hi (regs_subset _ (by decide))
    simp [u,Finsupp.update_apply,h0]
  have wlo := w.above
  refine ⟨owned_keep all same,(holds_read (holds_left h) (fun _ hh => hh.1.1)),?_,?_,?_,?_⟩
  · simpa [u,Finsupp.update_apply] using pc.brkReg
  · simpa [u,Finsupp.update_apply,c,childWindow] using pc.top
  · intro i hi
    have hp := (array_stored (holds_left parentFrame)) i hi
    rw [show u = m.update 0 c.ptr from rfl,Finsupp.update_apply,if_neg (by omega : w.ptr+i ≠ 0)] at hp
    exact hp
  · intro i hi
    have hp := (array_stored (holds_left (holds_right parentFrame))) i hi
    rw [show u = m.update 0 c.ptr from rfl,Finsupp.update_apply,if_neg (by omega : w.ptr+parent.length+1+i ≠ 0)] at hp
    exact hp

end LinftySVP.Layered.Enumeration.Impl.Amplify
