import LinftySVP.Layered.Impl.Build.Machine

/-! One iteration of the frozen loop body: the action text, the two register
tests, the selected site's `prepare`, the real `enter/child/leave` call under
its frozen contract, and `receive`. The model value is the child's typed result. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

/-! Shared bookkeeping: the control cell, the two register tests, the frame
across a call, and the model domination. -/

theorem ctl_lt (x : Ctx) : Main.ctl < x.w.hi := by
  have above := x.w.above
  have fit := x.fits.1
  change 256 < _
  omega

theorem word01 (w : Window) {z : ℤ} (h : z = 0 ∨ z = 1) : bits z ≤ (w.env 0).width := by
  have hw : 1 ≤ (w.env 0).width := by simp [Window.env]
  rcases h with rfl | rfl
  · exact Nat.zero_le _
  · exact hw

private theorem pos_of_one {m : Memory} {r : Fin 256} {n : ℕ} (hr : r.val = n) (h : m n = 1) :
    0 < m r.val := by rw [hr,h]; exact Int.one_pos

private theorem neg_of_zero {m : Memory} {r : Fin 256} {n : ℕ} (hr : r.val = n) (h : m n = 0) :
    ¬0 < m r.val := by rw [hr,h]; exact lt_irrefl 0

/-- The transfer after a false test only writes the owned control cell. -/
theorem post_ctl {code : Code} {x : Ctx} (M : Spec code x) (F : HProp) (o : Outcome x.a.n)
    (v : Memory) (h : holds (Owns (footprint x.w) ∗ F) v ∧ Landed x M.Frame o v) :
    holds (Owns (footprint x.w) ∗ F) (v.update Main.ctl 1) ∧
      Landed x M.Frame o (v.update Main.ctl 1) := by
  have above := x.w.above
  have ne : ∀ i, i ≠ 256 → (v.update Main.ctl 1) i = v i := fun i hi =>
    SameOutside.update_singleton v Main.ctl 1 i (fun h => hi (Finset.mem_singleton.mp h))
  refine ⟨owns_step h.1 ((SameOutside.refl _ _).update
    (Finset.mem_union_left _ (Finset.mem_range.mpr (by change 256 < 258; omega))) 1),?_⟩
  obtain ⟨-,land⟩ := h
  cases o with
  | next τ =>
      exact ⟨M.stable τ v _ land.1 (fun i lo _ => ne i (by omega)) (ne 0 (by omega))
        (ne 1 (by omega)) (ne 2 (by omega)),(ne 4 (by omega)).trans land.2⟩
  | done out =>
      obtain ⟨⟨base,brkReg,top,brk,room,head,word⟩,h4⟩ := land
      exact ⟨⟨(ne 0 (by omega)).trans base,(ne 1 (by omega)).trans brkReg,
        (ne 2 (by omega)).trans top,(ne 257 (by omega)).trans brk,room,
        (ne _ (by omega)).trans head,fun i hi => (ne _ (by omega)).trans (word i hi)⟩,
        (ne 4 (by omega)).trans h4⟩

/-- The frame and the returned packet at the caller after `leave`. -/
theorem returned {code : Code} {x : Ctx} (M : Spec code x) {σ : Node x.a.n}
    {q y : List ℤ} {m u : Memory} (fr : M.Frame σ m) (st : StagedAt x.w x.child x.payload q m)
    (ret : ReturnedAt x.w x.child y m u) : M.Frame σ u ∧ Back x y u :=
  ⟨M.stable σ m u fr ret.same (ret.base.trans st.base.symm) (ret.brkReg.trans st.brkReg.symm)
    (ret.top.trans st.top.symm),
   ⟨ret.base,ret.brkReg,ret.top,ret.brk,ret.room,ret.head,ret.word⟩⟩

/-- All payments of one iteration are covered by one reservation. -/
theorem dom_iter {α : Type} (m : Comp α) (a b p : ℕ) (r N : α → ℕ)
    (h : ∀ y, a+b+p+13+r y ≤ N y) :
    Dom ((Comp.pay a (Comp.pure ())).bind fun _ =>
        (Comp.pay b ((Comp.pay p (Comp.pure ())).bind fun _ =>
          (Comp.pay 13 m).bind fun res => Comp.pay (r res) (Comp.pure res))).bind fun res =>
            Comp.pay 0 (Comp.pure res))
      (m.bind fun res => Comp.pay (N res) (Comp.pure res)) := by
  simp only [pay_zero,Comp.bind_pure,Comp.pay_pure_bind,Comp.pay_pay]
  simp only [pay_bind,Comp.pure_bind,Comp.pay_pay]
  rw [← bind_pay]
  simp only [Comp.pay_pay]
  exact Dom.bind (Dom.refl m) (fun y _ => Dom.pay (by have := h y; omega) (Dom.refl _))

/-! The three segments of the body. -/

theorem actionSim (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (M : Spec code x) (σ : Node x.a.n) (good : σ.Good x) (L : ℕ) (F : HProp) (t : State)
    (live : t.halted = false) (owned : holds (Owns (footprint x.w) ∗ F) t.mem)
    (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (s.part .treeAction)) t
      (Comp.pay (unit x) (Comp.pure ()))
      (fun _ u => holds (Owns (footprint x.w) ∗ F) u ∧ M.Frame σ u ∧
        u 5 = (if σ.top = .leaf then 1 else 0) ∧ u 6 = (if σ.top = .fresh then 1 else 0)) := by
  obtain ⟨u,k,steps,hk,same,fru,r5,r6⟩ := M.action σ t.mem good fr
  rw [own.action]
  exact (Sim.ofSteps steps t rfl live hk ()).mono (fun _ v _ hv => by
    obtain ⟨-,rfl⟩ := hv
    exact ⟨owns_step owned same,fru,r5,r6⟩)

theorem nextSim (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx) (L : ℕ)
    {β : Type} (res : β) (post : β → Memory → Prop) (t : State) (live : t.halted = false)
    (h : post res t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (s.part .treeNext)) t
      (Comp.pay 0 (Comp.pure res)) post := by
  rw [own.next]
  exact (Sim.ofSteps (Steps.skip x.w t.mem) t rfl live le_rfl res).mono (fun y v _ hv => by
    obtain ⟨rfl,rfl⟩ := hv
    exact h)

theorem branchOffset {x : Ctx} {L : ℕ} {A B C : Text} {t : State} {β : Type}
    {m : Comp β} {post : β → Memory → Prop} (live : t.halted = false) (e5 : t.mem 5 = 0)
    (e6 : t.mem 6 = 1) (keep : ∀ y v, post y v → post y (v.update Main.ctl 1))
    (yes : ∀ u : State, u.mem = t.mem → u.halted = false →
      Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered B) u m post) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.ifPos 5 A (.ifPos 6 B C))) t
      (Comp.pay 4 m) post := by
  have h := Sim.ifFalse (r := 5) (x := A) live (neg_of_zero rfl e5) (ctl_lt x) (word01 x.w (Or.inl e5))
    (fun u hu liveU _ => Sim.ifTrue (r := 6) (z := C) liveU (pos_of_one rfl (by rw [hu]; exact e6))
      (ctl_lt x) (word01 x.w (Or.inr (by rw [hu]; exact e6)))
      (fun v hv liveV _ => yes v (hv.trans hu) liveV))
  rw [Comp.pay_pay] at h
  exact h.mono (fun y u _ hu => by
    obtain ⟨v,hv,rfl⟩ := hu
    exact keep y v hv)

theorem branchMerge {x : Ctx} {L : ℕ} {A B C : Text} {t : State} {β : Type}
    {m : Comp β} {post : β → Memory → Prop} (live : t.halted = false) (e5 : t.mem 5 = 0)
    (e6 : t.mem 6 = 0) (keep : ∀ y v, post y v → post y (v.update Main.ctl 1))
    (no : ∀ u : State, u.mem = t.mem → u.halted = false →
      Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered C) u m post) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.ifPos 5 A (.ifPos 6 B C))) t
      (Comp.pay 6 m) post := by
  have h := Sim.ifFalse (r := 5) (x := A) live (neg_of_zero rfl e5) (ctl_lt x) (word01 x.w (Or.inl e5))
    (fun u hu liveU _ => Sim.ifFalse (r := 6) (x := B) liveU (neg_of_zero rfl (by rw [hu]; exact e6))
      (ctl_lt x) (word01 x.w (Or.inl (by rw [hu]; exact e6)))
      (fun v hv liveV _ => no v (hv.trans hu) liveV))
  rw [Comp.pay_pay] at h
  exact h.mono (fun y u _ hu => by
    obtain ⟨v,⟨v',hv',rfl⟩,rfl⟩ := hu
    exact keep y _ (keep y v' hv'))

end LinftySVP.Layered.Main.Impl.Build
