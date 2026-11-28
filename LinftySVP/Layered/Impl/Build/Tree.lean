import LinftySVP.Layered.Impl.Build.Step
import LinftySVP.Layered.Impl.Build.Size

/-! The single placed while loop refines recursive DFS on every reachable activation. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

private def Valid (x : Ctx) : Outcome x.a.n → Prop
  | .done _ => True
  | .next σ => σ.Good x

private theorem list_valid (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (res)
    (ok : ∀ xs, res = .ok xs → Except.ok xs ∈ (build x.a.S x.d σ.level σ.c).value.support) :
    Valid x (afterList x σ res) := by
  cases res with
  | error e => trivial
  | ok xs =>
    have h := deliver_good x σ good xs (ok xs rfl)
    change Valid x (deliver x.basis σ.level xs σ.ctx)
    cases eqn : deliver x.basis σ.level xs σ.ctx <;> simp_all only [Valid]

private def Post (x : Ctx) (F : HProp) (out : List ℤ) (u : Memory) := holds (packet x.w out ∗ F) u

private theorem take_step {α : Type} {code : Code} {x : Ctx} (M : Spec code x)
    {σ : Node x.a.n} {L : ℕ} {F : HProp} {body : Text} (model : Comp α)
    (after : α → Outcome x.a.n) (cost : α → ℕ) (paid : ∀ y ∈ model.value.support, cost y+3 ≤ fee x)
    (t : State) (live : t.halted = false) (owned : holds (Owns (footprint x.w) ∗ F) t.mem)
    (fr : M.Frame σ t.mem) (guard : t.mem 4 = 1)
    (step : ∀ u : State, u.halted = false → holds (Owns (footprint x.w) ∗ F) u.mem → M.Frame σ u.mem →
      Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered body) u
        (model.bind fun y => Comp.pay (cost y) (Comp.pure y))
        (fun y m => holds (Owns (footprint x.w) ∗ F) m ∧ Landed x M.Frame (after y) m))
    (again : ∀ y ∈ model.value.support, ∀ u : State, u.halted = false →
      holds (Owns (footprint x.w) ∗ F) u.mem → Landed x M.Frame (after y) u.mem →
      Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.whilePos 4 body)) u
        (Comp.pay 3 (remaining x (after y))) (Post x F)) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.whilePos 4 body)) t
      (Comp.pay 3 (Comp.pay (fee x) (model.bind fun y => remaining x (after y)))) (Post x F) := by
  let mb := model.bind fun y => Comp.pay (cost y) (Comp.pure y)
  have values : mb.value = model.value := by simp [mb,Comp.value_bind]
  have loop := Sim.whileMore (r := 4) (body := body) (mb := mb)
    (f := fun y => Comp.pay 3 (remaining x (after y))) live
    (by change 0 < t.mem 4; omega) (ctl_lt x) (word01 _ (Or.inr guard))
    (fun u hm hl _ => step u hl (hm ▸ owned) (hm ▸ fr)) (by
      rintro y u hy hl _ ⟨v,hv,hu⟩
      rw [values] at hy
      obtain ⟨own,land⟩ := post_ctl M F (after y) v hv
      exact again y hy u hl (hu ▸ own) (hu ▸ land))
  apply loop.dom
  apply Dom.pay (le_refl 3)
  simp only [mb,Comp.bind_assoc,Comp.pay_pure_bind,Comp.pay_pay]
  exact Dom.bind_pay_le paid

theorem sim_loop {code : Code} {s : Image} (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x) (nw : NodeWordsBound x.r)
    (lw : ListWordsBound x.r) (co : s.CallAt x.r sm .offset) (cl : s.CallAt x.r sm .leaf)
    (cm : s.CallAt x.r sm .merge) (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (o : Outcome x.a.n)
    (valid : Valid x o) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (land : Landed x M.Frame o t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.whilePos 4 (body s))) t
      (Comp.pay 3 (remaining x o)) (Post x F) := by
  induction bound : weight o using Nat.strong_induction_on generalizing o t with
  | h bound ih =>
    cases o with
    | done out =>
      have ⟨outdata,zero⟩ := land
      apply (Sim.whileDone (r := 4) (body := body s) live (by change ¬ 0 < t.mem 4; omega)
        (ctl_lt x) (word01 x.w (Or.inl zero)) out).mono
      intro y v _ hv
      rw [hv.1,hv.2]
      have back := post_ctl M F (.done out) t.mem ⟨owned,land⟩
      exact packet_of_owns back.1 back.2.1
    | next σ =>
      have good : σ.Good x := valid
      have next (o' : Outcome x.a.n) (less : weight o' < rank σ) (valid' : Valid x o') :=
        ih (weight o') (bound ▸ less) (o := o') valid'
      change Sim _ _ _ _ _ _ (Comp.pay 3 (pending x σ)) _
      cases top : σ.top with
      | leaf =>
        rw [pending_leaf x σ top]
        apply take_step M _ _ _ (fun _ h => leaf_fee x h) t live owned land.1 land.2
          (iterLeaf code s own x sm M nw cl σ good top L hL F)
        intro res h u hl hu landed
        exact next _ (after_list_lt x σ (by simp [top]) res)
          (list_valid x σ good res (fun xs he => leaf_result x σ good top xs (he ▸ h))) u hl hu landed rfl
      | fresh =>
        rw [pending_shift x σ good top]
        apply take_step M _ _ _ (fun y _ => shift_fee x y) t live owned land.1 land.2
          (iterOffset code s own x sm M co σ good top L hL F)
        intro res h u hl hu landed
        apply next _ (after_offset_lt x σ good top res) _ u hl hu landed rfl
        cases res with
        | error e => trivial
        | ok v => exact offset_good x σ good top v h
      | merge xs ys =>
        rw [pending_merge x σ xs ys top]
        apply take_step M _ _ _ (fun _ h => merge_fee x σ good xs ys top h) t live owned land.1 land.2
          (iterMerge code s own x sm M lw cm σ good xs ys top L hL F)
        intro res h u hl hu landed
        exact next _ (after_list_lt x σ (by simp [top]) res)
          (list_valid x σ good res (fun out he => merge_result x σ good xs ys top out (he ▸ h)))
          u hl hu landed rfl

/-- The whole DFS text at one framed live entry of an available request. -/
theorem sim_build_spec (code : Code) (s : Image) (own : Code.Installed s code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (nw : NodeWordsBound r) (lw : ListWordsBound r)
    (co : s.CallAt r sm .offset) (cl : s.CallAt r sm .leaf) (cm : s.CallAt r sm .merge)
    (a : Input) (w : Window) (d : GridData a.n) (k : Fin (treeDepth a.n+1)) (c : Vec a.n)
    (hc : s.available r (.build d k c : Request a .build) w)
    (localSpec : ∀ fit, Nonempty (Spec code ⟨r,a,w,d,k,c,hc.1,fit⟩))
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (hs : holds (localPre w a (Request.levels (.build d k c : Request a .build))
      (Request.payload (.build d k c : Request a .build)) ∗ F) t.mem) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered s.buildText) t
      (mapC (answerWords listWords) (build a.S d k.val c))
      (fun y u => holds (packet w y ∗ F) u) := by
  let x : Ctx := ⟨r,a,w,d,k,c,hc.1,(holds_left hs).choose_spec.1⟩
  obtain ⟨M⟩ := localSpec x.fits
  have input : holds (packet w x.payload ∗ F) t.mem :=
    holds_mono (sep_mono (fun _ h => h.2) entails_refl) hs
  obtain ⟨u,j,path,afford,same,fr,guard⟩ := M.start t.mem (packetData (holds_left input))
  have run : Sim Main.ctl (w.unit L) L (w.env L) (lowered s.buildText) t
      ((Comp.pay (8*unit x) (Comp.pure ())).bind fun _ =>
        (Comp.pay 3 (remaining x (.next (root x)))).bind fun y => Comp.pure y) (Post x F) := by
    rw [buildText_eq s,own.start,own.finish]
    apply Sim.bind (Sim.ofSteps path t rfl live afford ())
    rintro ⟨⟩ v _ hl _ ⟨_,hm⟩
    have loop := sim_loop own x sm M nw lw co cl cm L hL F (.next (root x)) (root_good x) v hl
      (hm ▸ owns_step (owns_of_packet input) same) (hm ▸ And.intro fr guard)
    apply loop.bind
    intro y z _ hz _ post
    have out := (Sim.ofSteps (L := L) (Steps.skip w z.mem) z rfl hz le_rfl y).mono
      (post' := Post x F) (fun a m _ eqn => by rw [eqn.1,eqn.2]; exact post)
    simpa only [pay_zero] using out
  apply run.dom
  simp only [Comp.bind_pure,Comp.pay_pure_bind,Comp.pay_pay,remaining,root,pending_entry]
  change Dom (Comp.pay (8*unit x+3) ((chargedBuild x k.val c).bind fun y => Comp.pure (resultWords y)))
    ((build a.S d k.val c).bind fun y => Comp.pure (resultWords y))
  rw [← pay_bind]
  exact (charged_budget x _ _ (extra := 8*unit x+3) (by unfold fee; omega)).bind (fun _ _ => Dom.refl _)

/-- The whole DFS text at one framed live entry of an available request. -/
theorem sim_build (code : Code) (ok : Correct code) (s : Image) (own : Code.Installed s code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (hr : ReductionSpec r)
    (geo : GridGeometry r) (nw : NodeWordsBound r) (lw : ListWordsBound r)
    (co : s.CallAt r sm .offset) (cl : s.CallAt r sm .leaf) (cm : s.CallAt r sm .merge)
    (a : Input) (w : Window) (d : GridData a.n) (k : Fin (treeDepth a.n+1)) (c : Vec a.n)
    (hc : s.available r (.build d k c : Request a .build) w)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (hs : holds (localPre w a (Request.levels (.build d k c : Request a .build))
      (Request.payload (.build d k c : Request a .build)) ∗ F) t.mem) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered s.buildText) t
      (mapC (answerWords listWords) (build a.S d k.val c))
      (fun y u => holds (packet w y ∗ F) u) :=
  sim_build_spec code s own r sm nw lw co cl cm a w d k c hc
    (fun _ => ok _ hr geo nw lw) L hL F t live hs

end LinftySVP.Layered.Main.Impl.Build
