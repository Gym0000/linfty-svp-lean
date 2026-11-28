import LinftySVP.Layered.Impl.Basic.Call
import LinftySVP.Layered.Impl.Basic.Model

/-! Control glue shared by the call sites of a basic run: a wrapped call
between its caller-owned marshalling paths, and the live test after it. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

variable {w c : Window} {L : ℕ} {code : Stmt} {β γ : Type} {Pre : Memory → Prop} {m : Comp β}
  {post : β → Memory → Prop}

theorem USim.map {post₂ : γ → Memory → Prop} (g : β → γ) (h : USim w L code Pre m post)
    (hpost : ∀ y u, y ∈ m.value.support → post y u → post₂ (g y) u) :
    USim w L code Pre (m.bind fun y => Comp.pure (g y)) post₂ := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,fun s hs live => ⟨Sim.map g (h s hs live).1 hpost,(h s hs live).2⟩⟩

/-- The adapters' charges around a child model. -/
theorem wrap_eq {α : Type} (N : Comp α) :
    ((costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y) = Comp.pay 13 N := by
  unfold costed enterOps leaveOps
  rw [Comp.pay_pure_bind,bind_pay,Comp.bind_pure,Comp.pay_pay]

theorem small_word {z : ℤ} (h : z.natAbs ≤ w.hi) : bits z ≤ (w.env 0).width := by
  have word := Leaf.address_word (w := w) h
  change (Int.natAbs ((z.natAbs : ℕ) : ℤ)).size ≤ _ at word
  rw [Int.natAbs_natCast] at word
  exact word

/-- Marshal, call and read back: the charged model of one wrapped call. -/
theorem invoke_usim {ps : List ℤ} {pg : ℕ} (g : Geometry w c ps pg) {site : Site}
    {prep callee recv : Text} {cP cR : ℕ} {ys saved : List ℤ} {X : HProp} {N : Comp (List ℤ)}
    {dec : Memory → List ℤ}
    (comp : Component callee ⟨Unit,List ℤ,fun _ => staged w c (X ∗ Parked w c ps saved),
        fun y => resumed site w c (packet c y ∗ Parked w c ps saved),dec,
        fun _ => (costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y⟩ w L)
    (child : ∀ h, packet c ys h → X h) (room : saved.length+1 ≤ pg)
    (nonempty : ∀ y ∈ N.value.support, y ≠ [])
    {Entry : Memory → Prop} {Post : List ℤ → Memory → Prop}
    (prepare : ∀ mem, Entry mem → ∃ u j, Steps w prep mem u j ∧ j ≤ cP ∧
      SameOutside (footprint w) mem u ∧ Staged w c ps saved ys u)
    (receive : ∀ y ∈ N.value.support, ∀ u, Resumed w c site ps saved y u →
      ∃ u' j, Steps w recv u u' j ∧ j ≤ cR ∧ SameOutside (footprint w) u u' ∧ Post y u')
    (F : HProp) :
    USim w L (lowered (.seq prep (.seq callee recv))) (fun mem => Owns w F mem ∧ Entry mem)
      (Comp.pay (cP+cR+13) N) (fun y u => Owns w F u ∧ Post y u) := by
  have wrapped : ∀ y, y ∈ ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).value.support → y ∈ N.value.support := by
    intro y hy
    rwa [wrap_eq,Comp.value_pay] at hy
  have first : USim w L (lowered prep) (fun mem => Owns w F mem ∧ Entry mem)
      (Comp.pay cP (Comp.pure ())) (fun _ u => Owns w F u ∧ Staged w c ps saved ys u) := by
    refine (USim.ofPath (L := L) () (out := fun u => Owns w F u ∧ Staged w c ps saved ys u) ?_).imp
      (fun _ h => h) (fun _ u _ h => h.2)
    intro mem hm
    obtain ⟨u,j,steps,le,same,staged⟩ := prepare mem hm.2
    exact ⟨u,j,steps,le,hm.1.step same,staged⟩
  have second := call_usim g comp child room (fun y hy => nonempty y (wrapped y hy)) F
  have third : ∀ y ∈ N.value.support, USim w L (lowered recv)
      (fun u => Owns w F u ∧ Resumed w c site ps saved y u) (Comp.pay cR (Comp.pure y))
      (fun y' u => Owns w F u ∧ Post y' u) := by
    intro y hy
    refine (USim.ofPath (L := L) y (out := fun u => Owns w F u ∧ Post y u) ?_).imp
      (fun _ h => h) (fun y' u _ h => h.1 ▸ h.2)
    intro mem hm
    obtain ⟨u,j,steps,le,same,good⟩ := receive y hy mem hm.2
    exact ⟨u,j,steps,le,hm.1.step same,good⟩
  have all : USim w L (.seq (lowered prep) (.seq (lowered callee) (lowered recv)))
      (fun mem => Owns w F mem ∧ Entry mem)
      ((Comp.pay cP (Comp.pure ())).bind fun _ => ((costed enterOps ()).bind fun _ =>
        N.bind fun y => costed leaveOps y).bind fun y => Comp.pay cR (Comp.pure y))
      (fun y u => Owns w F u ∧ Post y u) :=
    USim.bind first (fun _ _ _ _ _ => rfl) fun _ _ =>
      USim.bind second (fun y y' u h h' => h.2.unique h'.2) fun y hy => third y (wrapped y hy)
  have model : ((Comp.pay cP (Comp.pure ())).bind fun _ => ((costed enterOps ()).bind fun _ =>
      N.bind fun y => costed leaveOps y).bind fun y => Comp.pay cR (Comp.pure y)) =
      Comp.pay (cP+cR+13) N := by
    rw [Comp.pay_pure_bind,wrap_eq,pay_bind,bind_pay,Comp.bind_pure,Comp.pay_pay,Comp.pay_pay]
    congr 1
    omega
  rw [← model]
  exact all

/-- A tagged wrapped call followed by the live test on register 3. -/
theorem stage_usim {α : Type} {inv next : Text} {k : ℕ} {M : Comp (Answer α)} {enc : α → List ℤ}
    {Landed : List ℤ → Memory → Prop} {Done : β → Memory → Prop} {fail : β} {ok : α → Comp β}
    (reg : Main.ctl < w.hi)
    (invoke : USim w L (lowered inv) Pre (Comp.pay k (mapC (answerWords enc) M)) Landed)
    (det : ∀ y y' u, Landed y u → Landed y' u → y = y')
    (flag : ∀ y u, Landed y u → u 3 = y.headI+1)
    (stable : ∀ b v, Done b v → Done b (v.update Main.ctl 1))
    (onFail : ∀ e, Except.error e ∈ M.value.support →
      ∀ u, Landed (answerWords enc (.error e)) u → Done fail u)
    (onOk : ∀ x, Except.ok x ∈ M.value.support →
      USim w L (lowered next) (Landed (answerWords enc (.ok x))) (ok x) Done) :
    USim w L (lowered (.seq inv (Image.whenLive next))) Pre
      (opStage k M enc (Comp.pay 0 (Comp.pure fail)) ok) Done := by
  have high : 256 < w.hi := reg
  unfold opStage
  refine USim.bind (a := lowered inv) (b := lowered (Image.whenLive next)) invoke det ?_
  intro y hy
  have hv : ∃ v, v ∈ M.value.support ∧ answerWords enc v = y := by
    rw [Comp.value_pay,value_mapC] at hy
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨v,hv,rfl⟩
  simp only [dite_eq_left hv]
  have spec := Classical.choose_spec hv
  revert spec
  generalize Classical.choose hv = v
  rintro ⟨vs,rfl⟩
  cases v with
  | ok x =>
    have value : ∀ mem, Landed (answerWords enc (.ok x)) mem → mem 3 = 1 := by
      intro mem hm
      rw [flag _ _ hm]
      rfl
    rw [onAnswer_ok]
    exact USim.ifTrue (r := (3 : Fin 256)) (fun mem hm => by change 0 < mem 3; rw [value mem hm]; decide)
      reg (fun mem hm => by change bits (mem 3) ≤ _; rw [value mem hm]; exact small_word (by simp; omega))
      (onOk x vs)
  | error e =>
    have idx : e.ctorIdx ≤ 4 := by cases e <;> decide
    have value : ∀ mem, Landed (answerWords enc (.error e)) mem → mem 3 = -(e.ctorIdx : ℤ) := by
      intro mem hm
      rw [flag _ _ hm]
      simp only [answerWords,List.headI_cons]
      push_cast
      ring
    rw [onAnswer_error]
    refine (USim.ifFalse (r := (3 : Fin 256)) (x := next) (z := .skip)
      (fun mem hm => by change ¬0 < mem 3; rw [value mem hm]; omega) reg
      (fun mem hm => by change bits (mem 3) ≤ _; rw [value mem hm]; exact small_word (by omega))
      (USim.ofPath (L := L) fail (out := Landed (answerWords enc (.error e)))
        (fun mem h => ⟨mem,0,Steps.skip w mem,le_rfl,h⟩))).imp (fun _ h => h) ?_
    rintro b u _ ⟨v,⟨rfl,hl⟩,rfl⟩
    exact stable _ _ (onFail e vs v hl)

end LinftySVP.Layered.Main.Impl.Basic
