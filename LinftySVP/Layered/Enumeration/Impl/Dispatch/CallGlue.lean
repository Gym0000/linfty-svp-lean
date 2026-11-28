import LinftySVP.Layered.Enumeration.Impl.Dispatch.LargeCall

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Basic Main.Impl.Compose

abbrev seedPayload (p : Prices) (a : Input) := [0] ++ seeded a ++ p.handle a
abbrev smallPayload (p : Prices) (a : Input) := wordsB a.B ++ p.handle a

def SeedStage (p : Prices) (a : Input) (F : HProp) (m : Memory) :=
  let w := rootWindow a
  let c := seedChild a
  let frame := Image.callFrame w c (seeded a) (p.handle a)
  holds (staged w c ((localPre c a 3 (seedPayload p a) ∗ virgin p a) ∗ frame) ∗ F) m

def SmallStage (p : Prices) (a : Input) (F : HProp) (m : Memory) :=
  let w := rootWindow a
  let c := seedChild a
  let frame := Image.callFrame w c (seeded a) (p.handle a)
  holds (staged w c ((localPre c a 3 (smallPayload p a) ∗ journalRep p a (.seed a)) ∗ frame) ∗ F) m

/-- Remaining deterministic paths for the fixed seed and rank-one staging
texts. Both own the complete local packet and frame the appropriate journal. -/
structure PrepareRemaining : Prop where
  seed : ∀ (p : Prices) (a : Input) (F : HProp) (m : Memory),
    holds ((ready a (rootWindow a) ∗ virgin p a) ∗ F) m →
    ∃ u k, Steps (p.window a) (prepareSeed p.layout) m u k ∧
      k ≤ seedGlue p.layout a - 5 ∧ SeedStage p a F u
  small : ∀ (p : Prices) (a : Input), a.n < 2 → ∀ (F : HProp) (m : Memory),
    SeededState p a (rootWindow a) F m →
    ∃ u k, Steps (p.window a) prepareSmall m u k ∧ k ≤ solverGlue a - 65 ∧ SmallStage p a F u

theorem budgeted_pure {α : Type} (k : ℕ) (x : α) : budgeted k (PMF.pure x) = costed k x := by
  cases h : budgeted k (PMF.pure x) with
  | mk d =>
    have de : d = PMF.pure (x,k) := by
      have e := congrArg Comp.dist h
      simpa [budgeted,PMF.pure_map] using e.symm
    change (⟨d⟩ : Comp α) = costed k x
    rw [de]
    cases h' : costed k x with
    | mk d' =>
      simpa [costed,Comp.dist_pay_pure] using congrArg Comp.dist h'

theorem gap (p : Prices) (a : Input) :
    (rootWindow a).ptr+(seeded a).length+1+(p.handle a).length+1 ≤ (seedChild a).ptr := by
  rw [Amplify.handle_length]
  exact le_rfl

theorem child_small {a : Input} {xs : List ℤ} {n : ℕ}
    (h : sized (seedChild a) a n xs) : (seedChild a).ptr < (seedChild a).hi := by
  have room := h.1
  change (seedChild a).ptr + xs.length + 1 + n*page a.n a.S ≤ (seedChild a).hi at room
  omega

theorem seed_call (stages : PrepareRemaining) (s : Image)
    (own : (dispatchCode s.prices.layout).Installed s) (call : s.CallAt .seed)
    (a : Input) (L : ℕ) (hl : s.limit ≤ L) (F : HProp) :
    USim (s.prices.window a) L (lowered (s.invoke .seed (by decide) s.candidateText))
      (fun m => holds ((ready a (rootWindow a) ∗ virgin s.prices a) ∗ F) m)
      (costed (seedOps s.prices a) ()) (fun _ => SeededState s.prices a (rootWindow a) F) := by
  let p := s.prices
  let r := s.base.image.reduction
  let w := rootWindow a
  let c := seedChild a
  let q := port p r a c .seed
  let A := Image.callFrame w c (seeded a) (p.handle a)
  let R := fun y => resumed .round w c (q.post y ∗ A)
  let f := seedGlue p.layout a - 5
  let fee := p.callback.atInput a
  have setup : USim (p.window a) L (lowered (prepareSeed p.layout))
      (fun m => holds ((ready a w ∗ virgin p a) ∗ F) m) (costed f ()) (fun _ => SeedStage p a F) := by
    refine USim.imp (USim.ofPath (t := prepareSeed p.layout) (w := p.window a) (c := f)
      () (out := SeedStage p a F) (stages.seed p a F)) (fun _ h => h) (fun _ _ _ h => h.2)
  obtain ⟨comp⟩ := call a w c .seed trivial ⟨le_rfl,le_rfl,trivial⟩
    (child_small (root_seed_room p a)) le_rfl le_rfl le_rfl (seeded a) (p.handle a) (gap p a) L hl ()
  have child : USim (p.window a) L (lowered (Image.call .seed s.candidateText))
      (SeedStage p a F) (costed (enterOps+(fee+leaveOps)) (p.handle a))
      (fun y m => y = p.handle a ∧ holds (R (p.handle a) ∗ F) m) := by
    have run : USim (p.window a) L (lowered (Image.call .seed s.candidateText))
        (SeedStage p a F) ((costed enterOps ()).bind fun _ =>
          (q.model ()).bind fun y => costed leaveOps y)
        (fun y m => holds (R y ∗ F) m) := USim.ofComponent comp () F
    have model : ((costed enterOps ()).bind fun _ =>
        (q.model ()).bind fun x => costed leaveOps x) =
        costed (enterOps+(fee+leaveOps)) (p.handle a) := by
      change ((costed enterOps ()).bind fun _ =>
        (costed fee (p.handle a)).bind fun x => costed leaveOps x) = _
      simp only [costed,Comp.pay_pure_bind,Comp.pay_pay]
    rw [model] at run
    refine run.imp (fun _ h => h) ?_
    intro y m hy h
    let out : List ℤ := y
    have hs : out ∈ (costed (enterOps+(fee+leaveOps)) (p.handle a)).value.support := hy
    rw [costed_value,PMF.mem_support_pure_iff] at hs
    have eq : y = p.handle a := hs
    exact ⟨eq,eq ▸ h⟩
  have receive : USim (p.window a) L (lowered receiveSeed)
      (fun m => holds (R (p.handle a) ∗ F) m) (costed 5 ()) (fun _ => SeededState p a w F) := by
    refine USim.imp (USim.ofPath (t := receiveSeed) (w := p.window a) (c := 5)
      () (out := SeededState p a w F) ?_) (fun _ h => h) (fun _ _ _ h => h.2)
    intro m hm
    let c' := Amplify.childWindow w (seeded a).length (p.handle a).length
    let J := journalRep p a (.seed a)
    have h : holds (resumed .round w c' ((packet c' (p.handle a) ∗ J) ∗
        Image.callFrame w c' (seeded a) (p.handle a)) ∗ F) m := hm
    obtain ⟨u,trace,res⟩ := receive_seed_path p a (Amplify.resumed_memory h)
    exact ⟨u,5,trace,le_rfl,res⟩
  have callThen := USim.bind child (fun _ _ _ h h' => h.1.trans h'.1.symm)
    (fun _ _ => receive.imp (fun _ h => h.2) (fun _ _ _ h => h))
  have run := USim.bind setup (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => callThen)
  unfold Image.invoke
  rw [own.1,own.2.1 _]
  change USim (p.window a) L _ _ (costed (seedOps p a) ()) _
  rw [← budgeted_pure]
  refine Amplify.USim.budget run ?_ ?_
  · simp only [Comp.value_bind,costed_value,PMF.pure_bind]
  · have h := Comp.opsLe_bind (Comp.opsLe_pay_pure f ())
      (fun _ _ => Comp.opsLe_bind (Comp.opsLe_pay_pure (enterOps+(fee+leaveOps)) (p.handle a))
        (fun _ _ => Comp.opsLe_pay_pure 5 ()))
    intro x hx
    have cost := h x hx
    have base : 5 ≤ seedGlue p.layout a := by unfold seedGlue; omega
    change x.2 ≤ seedOps p a
    unfold seedOps
    dsimp [f,fee] at cost
    omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
