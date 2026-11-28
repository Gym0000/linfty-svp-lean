import LinftySVP.Layered.Enumeration.Impl.Dispatch.CallGlue

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Basic Main.Impl.Compose

theorem small_call (stages : PrepareRemaining) (s : Image)
    (own : (dispatchCode s.prices.layout).Installed s) (call : s.CallAt .smallSolver)
    (a : Input) (hn : a.n < 2) (L : ℕ) (hl : s.limit ≤ L) (F : HProp) :
    USim (s.prices.window a) L (lowered (s.invoke .smallSolver (by decide) (s.part .exactSmall)))
      (SeededState s.prices a (rootWindow a) F)
      (costed (smallOps s.prices a) (smallSet a)) (dispatchPost s.prices a (rootWindow a) F) := by
  let p := s.prices
  let r := s.base.image.reduction
  let w := rootWindow a
  let c := seedChild a
  let q := port p r a c .small
  let A := Image.callFrame w c (seeded a) (p.handle a)
  let R := fun y => resumed .round w c (q.post y ∗ A)
  let f := solverGlue a - 65
  let fee := p.callback.atInput a
  have setup : USim (p.window a) L (lowered prepareSmall)
      (SeededState p a w F) (costed f ()) (fun _ => SmallStage p a F) := by
    refine USim.imp (USim.ofPath (t := prepareSmall) (w := p.window a) (c := f)
      () (out := SmallStage p a F) (stages.small p a hn F)) (fun _ h => h) (fun _ _ _ h => h.2)
  obtain ⟨comp⟩ := call a w c .small trivial ⟨le_rfl,le_rfl,hn⟩
    (child_small (root_small_room p a)) le_rfl le_rfl le_rfl (seeded a) (p.handle a) (gap p a) L hl ()
  have child : USim (p.window a) L (lowered (Image.call .smallSolver (s.part .exactSmall)))
      (SmallStage p a F) (costed (enterOps+(fee+leaveOps)) (smallSet a))
      (fun y m => y = smallSet a ∧ holds (R (smallSet a) ∗ F) m) := by
    have run : USim (p.window a) L (lowered (Image.call .smallSolver (s.part .exactSmall)))
        (SmallStage p a F) ((costed enterOps ()).bind fun _ =>
          (q.model ()).bind fun y => costed leaveOps y)
        (fun y m => holds (R y ∗ F) m) := USim.ofComponent comp () F
    have model : ((costed enterOps ()).bind fun _ =>
        (q.model ()).bind fun x => costed leaveOps x) =
        costed (enterOps+(fee+leaveOps)) (smallSet a) := by
      change ((costed enterOps ()).bind fun _ =>
        (costed fee (smallSet a)).bind fun x => costed leaveOps x) = _
      simp only [costed,Comp.pay_pure_bind,Comp.pay_pay]
    rw [model] at run
    refine run.imp (fun _ h => h) ?_
    intro y m hy h
    let out : Finset (Vec a.n) := y
    have hs : out ∈ (costed (enterOps+(fee+leaveOps)) (smallSet a)).value.support := hy
    rw [costed_value,PMF.mem_support_pure_iff] at hs
    have eq : y = smallSet a := hs
    exact ⟨eq,eq ▸ h⟩
  have receive : USim (p.window a) L (lowered (Amplify.returnHandle 0))
      (fun m => holds (R (smallSet a) ∗ F) m) (costed 65 (smallSet a)) (dispatchPost p a w F) := by
    refine USim.imp (USim.ofPath (t := Amplify.returnHandle 0) (w := p.window a) (c := 65)
      (smallSet a) (out := dispatchPost p a w F (smallSet a)) ?_)
      (fun _ h => h) (fun _ _ _ h => h.1.symm ▸ h.2)
    intro m hm
    let c' := Amplify.childWindow w (seeded a).length (p.handle a).length
    let J := collection p a 2 (smallSet a)
    have h : holds (resumed .round w c' ((packet c' (p.handle a) ∗ J) ∗
        Image.callFrame w c' (seeded a) (p.handle a)) ∗ F) m := hm
    obtain ⟨u,trace,res⟩ := receive_solver_path p a (Nat.le_add_right ..) (Amplify.resumed_memory h)
    exact ⟨u,65,trace,le_rfl,res⟩
  have callThen := USim.bind child (fun _ _ _ h h' => h.1.trans h'.1.symm)
    (fun _ _ => receive.imp (fun _ h => h.2) (fun _ _ _ h => h))
  have run := USim.bind setup (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => callThen)
  unfold Image.invoke
  rw [own.2.2.1,own.2.2.2.1 _]
  change USim (p.window a) L _ _ (costed (smallOps p a) (smallSet a)) _
  rw [← budgeted_pure]
  refine Amplify.USim.budget run ?_ ?_
  · simp only [Comp.value_bind,costed_value,PMF.pure_bind]
  · have h := Comp.opsLe_bind (Comp.opsLe_pay_pure f ())
      (fun _ _ => Comp.opsLe_bind (Comp.opsLe_pay_pure (enterOps+(fee+leaveOps)) (smallSet a))
        (fun _ _ => Comp.opsLe_pay_pure 65 (smallSet a)))
    intro x hx
    have cost := h x hx
    have base : 65 ≤ solverGlue a := by unfold solverGlue; omega
    change x.2 ≤ smallOps p a
    unfold smallOps
    dsimp [f,fee] at cost
    omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
