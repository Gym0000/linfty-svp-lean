import LinftySVP.Layered.Impl.ReduceBasis.SlidePlane

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSwitch
open Algorithm Structured Kit ArrayKernel SlideSteps MV

theorem skip (D : Finset ℕ) (P : Memory → Prop) : SlideSteps.Fragment .skip D P P :=
  ⟨⟨0,0,0⟩,fun w _ m h => ⟨m,0,Steps.skip w m,le_rfl,SameOutside.refl D m,h⟩⟩

theorem atom (o : I) (D : Finset ℕ) (P Q : Memory → Prop) (det : ∀ r, o.lower bank 0≠.fairBit r)
    (agree : ∀ a b, P a → P b → atomBudget (o.lower bank 0).instruction a=atomBudget (o.lower bank 0).instruction b)
    (effect : ∀ u, P u → let v := (o.lower bank 0).eval u false
      SameOutside D u v ∧ Q v) : SlideSteps.Fragment (op o) D P Q := by
  by_cases entry : ∃ u, P u
  · obtain ⟨a,ha⟩ := entry
    let b := atomBudget (o.lower bank 0).instruction a
    refine ⟨b,fun w fit m h => ?_⟩
    have room : (atomBudget (o.lower bank 0).instruction m).fits w := agree a m ha h ▸ fit
    have safe : safeOp w m (o.lower bank 0) := by
      refine ⟨fun i hi => Nat.lt_of_succ_le ((Finset.le_sup (f := fun j : ℕ => j+1) (List.mem_toFinset.mpr hi)).trans room.1),
        fun z hz => (Finset.le_sup (f := bits) (List.mem_toFinset.mpr hz)).trans room.2⟩
    exact ⟨_,1,Steps.atom o det safe,le_rfl,effect m h⟩
  · exact ⟨⟨0,0,0⟩,fun _ _ m h => False.elim (entry ⟨m,h⟩)⟩

def select (a b : R) (yes no : Text) (endSkip : Bool := false) : Text :=
  let test := Named.Stmt.ifPos 144 yes no
  .seq (op (.sub 144 a b)) (if endSkip then .seq test .skip else test)

theorem branch {P Q : Memory → Prop} {D : Finset ℕ} {yes no : Text} (a b : R) (x y : ℤ)
    (va : ∀ u, P u → u a.val=x) (vb : ∀ u, P u → u b.val=y)
    (temp : 144∈D) (hc : ctl∈D) (stable : ∀ m value, P m → P (m.update 144 value))
    (reset : ∀ m, Q m → Q (m.update ctl 1))
    (left : y<x → SlideSteps.Fragment yes D P Q) (right : ¬y<x → SlideSteps.Fragment no D P Q)
    (endSkip : Bool := false) : SlideSteps.Fragment (select a b yes no endSkip) D P Q := by
  let I (m : Memory) := P m ∧ m 144=x-y
  have init : SlideSteps.Fragment (op (.sub 144 a b)) D P I := by
    apply atom (det := by simp [Named.Op.lower])
    · intro m v hm hv
      simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,va m hm,va v hv,vb m hm,vb v hv]
    · intro m hm
      have f := (SameOutside.refl D m).update temp (x-y)
      simpa [I,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,va m hm,vb m hm] using
        And.intro f (And.intro (stable m (x-y) hm) (show (m.update 144 (x-y)) 144=x-y by simp))
  have test : SlideSteps.Fragment (.ifPos 144 yes no) D I Q := by
    by_cases lt : y<x
    · exact Fragment.yes (x := x-y) (by omega) (fun _ h => h.2) ((left lt).weaken (fun _ h => h.1) (fun _ => id))
    · exact Fragment.no (x := x-y) (by omega) (fun _ h => h.2) hc reset ((right lt).weaken (fun _ h => h.1) (fun _ => id))
  cases endSkip
  · exact init.seq test
  · exact init.seq (test.seq (skip D Q))

theorem literal (D : Finset ℕ) (r : R) (z : ℤ) (inside : r.val∈D) (P : Memory → Prop) :
    SlideSteps.Fragment (op (.const r z)) D P (fun m => m r.val=z) := by
  apply atom (det := by simp [Named.Op.lower])
  · intros; rfl
  · intro u _
    simpa [Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using
      And.intro ((SameOutside.refl D u).update inside z) (show (u.update r.val z) r.val=z by simp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSwitch
