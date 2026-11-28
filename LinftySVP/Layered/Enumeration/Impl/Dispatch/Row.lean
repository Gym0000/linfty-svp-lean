import LinftySVP.Layered.Enumeration.Impl.Dispatch.Header

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model
open Main.Impl.Basic
open Amplify (PortSimulation rowOfSimulation result_decode)

def seedGlue (L : Layout) (a : Input) : ℕ :=
  34*a.S+5*a.n+5*(L.coordinate.degree+L.slotPoly.degree)+8*(seeded a).length+256

def solverGlue (a : Input) : ℕ := 8*(seeded a).length+256

def seedOps (p : Prices) (a : Input) :=
  p.callback.atInput a + (enterOps+leaveOps) + seedGlue p.layout a

def smallOps (p : Prices) (a : Input) :=
  p.callback.atInput a + (enterOps+leaveOps) + solverGlue a

def largeOps (p : Prices) (a : Input) :=
  (a.n + 2)*p.roundFee a + (enterOps+leaveOps) + solverGlue a

abbrev dispatchPost (p : Prices) (a : Input) (w : Window) (F : HProp) :=
  fun y m => holds (resultRep p a w (p.slots a) y ∗ F) m

/-- The three charged invocations that the dimension test and final dispatch
compose. Each invocation contains its installed prepare and receive text. -/
structure Remaining : Prop where
  seed : ∀ (s : Image), (dispatchCode s.prices.layout).Installed s →
    ResourceBounds s.prices s.base → s.CallAt .seed →
    ∀ (a : Input) (L : ℕ), s.limit ≤ L → ∀ F : HProp,
      let p := s.prices
      let w := rootWindow a
      USim (p.window a) L (lowered (s.invoke .seed (by decide) s.candidateText))
        (fun m => holds ((ready a w ∗ virgin p a) ∗ F) m)
        (costed (seedOps p a) ()) (fun _ => SeededState p a w F)
  small : ∀ (s : Image), (dispatchCode s.prices.layout).Installed s →
    ResourceBounds s.prices s.base → s.CallAt .smallSolver →
    ∀ (a : Input), a.n < 2 → ∀ L, s.limit ≤ L → ∀ F : HProp,
      let p := s.prices
      let w := rootWindow a
      USim (p.window a) L (lowered (s.invoke .smallSolver (by decide) (s.part .exactSmall)))
        (SeededState p a w F) (costed (smallOps p a) (smallSet a)) (dispatchPost p a w F)
  large : ∀ (s : Image), (dispatchCode s.prices.layout).Installed s →
    ResourceBounds s.prices s.base → s.CallAt .largeSolver →
    ∀ (a : Input), 2 ≤ a.n → ∀ L, s.limit ≤ L → ∀ F : HProp,
      let p := s.prices
      let w := rootWindow a
      USim (p.window a) L (lowered (s.invoke .largeSolver (by decide) s.amplifyText))
        (SeededState p a w F)
        (budgeted (largeOps p a)
          ((collectRounds s.base.image.reduction a (a.n + 1)).value.map (fun t => t.1.S)))
        (dispatchPost p a w F)

private theorem glue_eq (L : Layout) (a : Input) :
    seedGlue L a + solverGlue a = wrapper L a := by
  unfold seedGlue solverGlue wrapper
  omega

private theorem paid_small (p : Prices) (a : Input) (paid : Covers p dispatchNeed) :
    seedOps p a+5+(1+smallOps p a) ≤ p.dispatchFee a := by
  have h := (fees p a paid).1
  rw [← glue_eq] at h
  unfold seedOps smallOps
  omega

private theorem paid_large (p : Prices) (a : Input) (paid : Covers p dispatchNeed) :
    seedOps p a+5+(3+largeOps p a) ≤ p.dispatchFee a := by
  have h := (fees p a paid).2
  rw [← glue_eq] at h
  unfold seedOps largeOps
  omega

private abbrev SolverEntry (p : Prices) (a : Input) (F : HProp) (u : Memory) :=
  SeededState p a (rootWindow a) F u ∧ u 5 = 2-(a.n : ℤ)

private theorem branch_sim (rem : Remaining) (s : Image)
    (own : (dispatchCode s.prices.layout).Installed s) (res : ResourceBounds s.prices s.base)
    (sm : s.CallAt .smallSolver) (lg : s.CallAt .largeSolver) (a : Input)
    (L : ℕ) (hl : s.limit ≤ L) (F : HProp) (paid : Covers s.prices dispatchNeed) :
    USim (s.prices.window a) L
      (lowered (.ifPos 5 (s.invoke .smallSolver (by decide) (s.part .exactSmall))
        (s.invoke .largeSolver (by decide) s.amplifyText)))
      (SolverEntry s.prices a F)
      (budgeted (s.prices.dispatchFee a - (seedOps s.prices a+5))
        (solveSet s.base.image.reduction a).value)
      (dispatchPost s.prices a (rootWindow a) F) := by
  let p := s.prices
  let w := rootWindow a
  let r := s.base.image.reduction
  let pre := SolverEntry p a F
  have bank : ctl < (p.window a).hi := Amplify.bankFits
  have width (m : Memory) (h : pre m) : bits (m 5) ≤ ((p.window a).env 0).width := by
    rw [h.2]
    exact test_word p a
  by_cases hs : a.n < 2
  · have hit (m : Memory) (h : pre m) : 0 < m 5 := by rw [h.2]; omega
    have branch := (rem.small s own res sm a hs L hl F).imp (fun _ (h : pre _) => h.1)
      (fun _ _ _ h => h)
    have sim := USim.ifTrue (r := (5 : Fin 256))
      (z := s.invoke .largeSolver (by decide) s.amplifyText) hit bank width branch
    refine Amplify.USim.budget sim ?_ ?_
    · simp [solveSet,hs,Comp.value_pay,costed_value]
    · have cost := Comp.opsLe_pay 1 (Comp.opsLe_pay_pure (smallOps p a) (smallSet a))
      intro y hy
      have h := cost y hy
      have pay := paid_small p a paid
      change y.2 ≤ p.dispatchFee a - (seedOps p a+5)
      omega
  · have off (m : Memory) (h : pre m) : ¬0 < m 5 := by rw [h.2]; omega
    have branch := (rem.large s own res lg a (by omega) L hl F).imp
      (fun _ (h : pre _) => h.1) (fun _ _ _ h => h)
    have returned := USim.ifFalse (r := (5 : Fin 256))
      (x := s.invoke .smallSolver (by decide) (s.part .exactSmall)) off bank width branch
    have sim := returned.imp (fun _ (h : pre _) => h)
      (fun _ _ _ h => by
        obtain ⟨u,hu,eq⟩ := h
        exact eq.symm ▸ result_control hu)
    refine Amplify.USim.budget sim ?_ ?_
    · simp [solveSet,hs,Comp.value_pay,value_mapC]
    · have cost := Comp.opsLe_pay 3
        (budgeted_ops (largeOps p a) ((collectRounds r a (a.n + 1)).value.map (fun t => t.1.S)))
      intro y hy
      have h := cost y (by simpa only using hy)
      have pay := paid_large p a paid
      change y.2 ≤ p.dispatchFee a - (seedOps p a+5)
      omega

private theorem dispatch_sim (rem : Remaining) (s : Image)
    (own : (dispatchCode s.prices.layout).Installed s) (paid : Covers s.prices dispatchNeed)
    (res : ResourceBounds s.prices s.base) (se : s.CallAt .seed)
    (sm : s.CallAt .smallSolver) (lg : s.CallAt .largeSolver) (a : Input) :
    PortSimulation s a s.dispatchText
      (port s.prices s.base.image.reduction a (rootWindow a) .dispatch) := by
  intro L hl x F
  let p := s.prices
  let w := rootWindow a
  let r := s.base.image.reduction
  let b := budgeted (p.dispatchFee a - (seedOps p a+5)) (solveSet r a).value
  have seed := rem.seed s own res se a L hl F
  have read := read_dim_sim p a w le_rfl L F
  have branch := branch_sim rem s own res sm lg a L hl F paid
  have tail := USim.bind read (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ =>
    USim.bind (subtract_sim p a w L F) (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => branch))
  have run := USim.bind seed (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => tail)
  have cover : seedOps p a+5 ≤ p.dispatchFee a := by have := paid_small p a paid; omega
  change USim (p.window a) L
    (.seq (lowered (s.invoke .seed (by decide) s.candidateText))
      (.seq (lowered (block Amplify.dimensionOps)) (.seq (lowered subtractTwo)
        (lowered (.ifPos 5 (s.invoke .smallSolver (by decide) (s.part .exactSmall))
          (s.invoke .largeSolver (by decide) s.amplifyText))))))
    (fun m => holds ((ready a w ∗ virgin p a) ∗ F) m)
    (budgeted (p.dispatchFee a) (solveSet r a).value) (dispatchPost p a w F)
  refine Amplify.USim.budget run ?_ ?_
  · simp only [Comp.value_bind,costed_value,budgeted_value,PMF.pure_bind]; rfl
  · have cost := Comp.opsLe_bind (Comp.opsLe_pay_pure (seedOps p a) ())
      (fun _ _ => Comp.opsLe_bind (Comp.opsLe_pay_pure 3 ()) (fun _ _ =>
        Comp.opsLe_bind (Comp.opsLe_pay_pure 2 ()) (fun _ _ =>
          budgeted_ops (p.dispatchFee a - (seedOps p a+5)) (solveSet r a).value)))
    intro y hy
    have h := cost y hy
    change y.2 ≤ p.dispatchFee a
    omega

def dispatchExportOfRemaining (remaining : Remaining) : DispatchExport where
  code := dispatchCode
  need := dispatchNeed
  row s own paid res se sm lg := by
    apply rowOfSimulation s .dispatchAll
    · intro a w q
      cases q
      rfl
    · intro a w q
      cases q
      exact fun _ _ h => result_decode h
    · intro a w q ok
      cases q
      have eq : w = rootWindow a := ok.2.2
      subst w
      exact dispatch_sim remaining s own paid res se sm lg a

end LinftySVP.Layered.Enumeration.Impl.Dispatch
