import LinftySVP.Layered.Enumeration.Impl.Dispatch.PrepareLarge

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic

theorem large_call (s : Image) (installed : (dispatchCode s.prices.layout).Installed s)
    (res : ResourceBounds s.prices s.base) (call : s.CallAt .largeSolver)
    (a : Input) (hn : 2 ≤ a.n) (L : ℕ) (hl : s.limit ≤ L) (F : HProp) :
    USim (s.prices.window a) L (lowered (s.invoke .largeSolver (by decide) s.amplifyText))
      (SeededState s.prices a (rootWindow a) F)
      (budgeted (largeOps s.prices a)
        ((collectRounds s.base.image.reduction a (a.n + 1)).value.map (fun t => t.1.S)))
      (dispatchPost s.prices a (rootWindow a) F) := by
  let p := s.prices
  let w := rootWindow a
  let c := seedChild a
  let r := s.base.image.reduction
  let xs := seeded a ++ p.handle a
  let q := port p r a c .amplify
  let lay := Image.callFrame w c (seeded a) (p.handle a)
  let P := staged w c (q.pre () ∗ lay)
  let R := fun y => resumed .round w c (q.post y ∗ lay)
  let post := dispatchPost p a w F
  let remain := (a.n + 2)*p.roundFee a
  let model := ((collectRounds r a (a.n + 1)).value.map (fun t => t.1.S))
  let law := (costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y
  let prep := 8*xs.length+21
  have handleLen := Amplify.handle_length p a
  have gap : w.ptr+(seeded a).length+1+(p.handle a).length+1 ≤ c.ptr := by
    rw [handleLen]
    exact le_rfl
  have fits : c.ptr+xs.length+1 ≤ c.hi := (Nat.le_add_right ..).trans (root_large_room p a).1
  obtain ⟨comp⟩ := call a w c .amplify trivial ⟨le_rfl,le_rfl,trivial⟩ (by omega) le_rfl
    le_rfl le_rfl (seeded a) (p.handle a) gap L hl ()
  have setup : USim (p.window a) L (lowered prepareLarge) (SeededState p a w F)
      (costed prep ()) (fun _ u => holds (P ∗ F) u) := by
    refine USim.imp (USim.ofPath (t := prepareLarge) (w := p.window a) (c := prep) ()
      (out := fun u => holds (P ∗ F) u) ?_) (fun _ h => h) (fun _ _ _ h => h.2)
    intro m h
    obtain ⟨u,run,out⟩ := prepare_large p a h
    exact ⟨u,prep,run,le_rfl,out⟩
  have called : USim (p.window a) L (lowered (Image.call .largeSolver s.amplifyText))
      (fun m => holds (P ∗ F) m) law (fun y u => holds (R y ∗ F) u) := USim.ofComponent comp () F
  have det (x y : Finset (Vec a.n)) (u : Memory)
      (hx : holds (R x ∗ F) u) (hy : holds (R y ∗ F) u) : x = y := by
    have read (y : Finset (Vec a.n)) (hh : holds (R y ∗ F) u) :
        readCollection p a (u.update 0 c.ptr) = y := by
      have moved : holds (((resultRep p a c (p.slots a) y) ∗ lay) ∗ F) (u.update 0 c.ptr) :=
        holds_write hh (fun _ h => ⟨⟨_,h.1.1⟩,h.1.2⟩)
      exact Amplify.result_decode (holds_left (holds_left moved))
    exact (read x hx).symm.trans (read y hy)
  have receive (y : Finset (Vec a.n)) :
      USim (p.window a) L (lowered (Amplify.returnHandle 0)) (fun m => holds (R y ∗ F) m)
        (costed 65 y) post := by
    refine USim.imp (USim.ofPath (t := Amplify.returnHandle 0) (w := p.window a) (c := 65)
      y (out := post y) ?_) (fun _ h => h) (fun _ _ _ h => h.1.symm ▸ h.2)
    intro m h
    let J := collection p a (p.slots a) y
    have hm : holds (resumed .round w (Amplify.childWindow w (seeded a).length (p.handle a).length)
        ((packet (Amplify.childWindow w (seeded a).length (p.handle a).length) (p.handle a) ∗ J) ∗
          Image.callFrame w (Amplify.childWindow w (seeded a).length (p.handle a).length)
            (seeded a) (p.handle a)) ∗ F) m := h
    have ret := Amplify.resumed_memory (p := p) (a := a) hm
    obtain ⟨u,path,out⟩ := receive_solver_path p a le_rfl ret
    exact ⟨u,65,path,le_rfl,out⟩
  have run := USim.bind setup (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => USim.bind called det (fun y _ => receive y))
  unfold Image.invoke
  rw [installed.2.2.2.2.1,installed.2.2.2.2.2 (by decide)]
  refine Amplify.USim.budget run ?_ ?_
  · change (((costed prep ()).bind fun _ =>
      ((costed enterOps ()).bind fun _ =>
        (q.model ()).bind fun y => costed leaveOps y).bind fun y => costed 65 y).value) = model
    simp only [Comp.value_bind,costed_value,PMF.pure_bind,PMF.bind_pure]
    exact budgeted_value _ _
  · have childFee : (q.model ()).OpsLe remain := budgeted_ops _ _
    have b := Comp.opsLe_bind (Comp.opsLe_pay_pure prep ())
      (fun _ _ => Comp.opsLe_bind
        (Comp.opsLe_bind (Comp.opsLe_pay_pure enterOps ()) (fun _ _ =>
          Comp.opsLe_bind childFee (fun y _ => Comp.opsLe_pay_pure leaveOps y)))
        (fun y _ => Comp.opsLe_pay_pure 65 y))
    intro x hx
    have le := b x hx
    change x.2 ≤ largeOps p a
    apply le.trans
    change prep + (enterOps + (remain + leaveOps) + 65) ≤ largeOps p a
    simp only [prep,xs,List.length_append,handleLen,largeOps,solverGlue]
    change 8*((seeded a).length+6)+21+(enterOps+(remain+leaveOps)+65) ≤
      remain+(enterOps+leaveOps)+(8*(seeded a).length+256)
    omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
