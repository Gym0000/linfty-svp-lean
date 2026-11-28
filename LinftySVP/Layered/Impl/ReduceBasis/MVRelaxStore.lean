import LinftySVP.Layered.Impl.ReduceBasis.MVSlotWrite
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def storeWrites (k d : ℕ) := insert 190 vecTemps ∪ words k (d+1)

/-- Install the tag and vector and expose the verified operands of the copy. -/
theorem store_stages {d} (z : Coeff d) (dp k : ℕ) (a : Memory)
    (dst : a slot.val=(k : ℤ)) (src : a trial.val=(dp : ℤ)) (high : 257<dp) (sep : dp+d≤k)
    (vec : CoeffAt a dp z) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    ∃ b c u, Physical (op (.store slot two)) a b ∧ Physical (op (.add old slot one)) b c ∧
      Physical (copyZ old trial) c u ∧ c old.val=((k+1 : ℕ) : ℤ) ∧ c trial.val=(dp : ℤ) ∧
      c rank.val=(d : ℤ) ∧ Literals c ∧ SameOutside (storeWrites k d) a u ∧ u k=2 ∧
      (∀ i : Fin d, u (k+1+i.val)=z i) := by
  have kh : 257<k := by omega
  let b := a.update k 2
  have tag : Physical (op (.store slot two)) a b := by
    have point : a 192=(k : ℤ) := dst
    simpa [b,op,slot,two,Named.Op.lower,bank,Op.eval,point,lit.2.2] using
      (Physical.instruction (.store slot two) a (by simp [Named.Op.lower]))
  let c := b.update 190 (k+1 : ℕ)
  have p' : b 192=(k : ℤ) := by simp [b,Finsupp.update_apply,show 192≠k by omega]; exact dst
  have l1 : b 45=1 := by simp [b,Finsupp.update_apply,show 45≠k by omega,lit.2.1]
  have first : Physical (op (.add old slot one)) b c := by
    simpa [c,op,old,slot,one,Named.Op.lower,bank,Op.eval,p',l1] using
      (Physical.instruction (.add old slot one) b (by simp [Named.Op.lower]))
  have ac : SameOutside {190,k} a c :=
    ((SameOutside.refl _ _).update (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) 2).update (by simp) _
  have eq (r : R) (ne : r.val≠190) := ac r.val (by have := r.isLt; simp [ne]; omega)
  have csrc : c trial.val=(dp : ℤ) := (eq trial (by decide)).trans src
  have cdst : c old.val=((k+1 : ℕ) : ℤ) := by simp [c,old]
  have lc : Literals c := ⟨(eq 44 (by decide)).trans lit.1,(eq 45 (by decide)).trans lit.2.1,(eq 46 (by decide)).trans lit.2.2⟩
  have rep : CoeffAt c dp z := Or.inr ⟨high,fun i =>
    (ac _ (by have := i.isLt; simp; omega)).trans (vec.elim (fun u => by omega) (fun v => v.2 i))⟩
  have rankC := (eq rank (by decide)).trans dim
  obtain ⟨u,copy,cu,out⟩ := copyZ_path old trial (k+1) dp z c (by omega) (by decide) (by decide)
    cdst csrc rankC lc rep (ReadableDuring.left (by omega))
  have ck : c k=2 := by simp [c,b,Finsupp.update_apply,show k≠190 by omega]
  have kept : u k=2 := (cu _ (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans ck
  have written : SameOutside (storeWrites k d) a u := by
    apply (ac.mono ?_).trans (cu.mono ?_)
    · intro l hl; rcases Finset.mem_insert.mp hl with rfl|hl
      · simp [storeWrites]
      · obtain rfl := Finset.mem_singleton.mp hl; simp [storeWrites,words]
    · intro l hl
      rcases Finset.mem_union.mp hl with h|h
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
      · apply Finset.mem_union_right; simp [words] at h ⊢; omega
  exact ⟨b,c,u,tag,first,copy,cdst,csrc,rankC,lc,written,kept,out.elim (fun e => by omega) And.right⟩

theorem store_path {d} (z : Coeff d) (A : Table d) (j : Fin A.size) (dp tb : ℕ) (a : Memory)
    (tab : Slots.At A tb a) (dst : a slot.val=(Slots.atIndex tb d j.val : ℤ)) (src : a trial.val=(dp : ℤ))
    (high : 257<dp) (sep : dp+d≤tb) (vec : CoeffAt a dp z) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    let k := Slots.atIndex tb d j.val
    ∃ b, Physical store a b ∧ SameOutside (storeWrites k d) a b ∧ Slots.At (A.setIfInBounds j.val (some (z,true))) tb b := by
  intro k
  obtain ⟨_,_,u,tag,first,copy,_,_,_,_,written,kept,values⟩ :=
    store_stages z dp k a dst src high (sep.trans (Nat.le_add_right ..)) vec dim lit
  have toBank : storeWrites k d⊆Face.bankArea ∪ words k (d+1) :=
    Finset.union_subset_union (by decide : insert 190 vecTemps⊆Face.bankArea) (by rfl)
  exact ⟨u,tag.seq (first.seq (copy.seq (Physical.skip _))),written,
    tab.assign j z true (written.mono toBank) kept values⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
