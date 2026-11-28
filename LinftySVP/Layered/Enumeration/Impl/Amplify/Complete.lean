import LinftySVP.Layered.Enumeration.Impl.Amplify.Row
import LinftySVP.Layered.Enumeration.Impl.Amplify.KeepCall

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Basic
open scoped Classical

private def liftMinima {a : Input} (m : MinSet a.B) (law : PMF (MinSet a.B)) (y : Finset (Vec a.n)) :
    MinSet a.B :=
  if h : ∃ b ∈ law.support, b.S = y then h.choose else m

private theorem liftMinima_eq {a : Input} {m : MinSet a.B} {law : PMF (MinSet a.B)}
    {x : MinSet a.B} (h : x ∈ law.support) : liftMinima m law x.S = x := by
  have hit : ∃ b ∈ law.support, b.S = x.S := ⟨x,h,rfl⟩
  simp only [liftMinima,dif_pos hit]
  exact minima_unique hit.choose_spec.2

private theorem liftMinima_set {a : Input} {m : MinSet a.B} {law : PMF (MinSet a.B)}
    {y : Finset (Vec a.n)} (h : y ∈ (law.map MinSet.S).support) : (liftMinima m law y).S = y := by
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact congrArg MinSet.S (liftMinima_eq hx)

private theorem count_charge (p : Prices) (a : Input) :
    firstRoundOps p a + keepOps p a ≤ roundBodyCost p a := by
  unfold firstRoundOps keepOps roundBodyCost iterationGlue Prices.roundFee
  simp only [payload,List.length_append,handle_length]
  unfold enterOps leaveOps
  omega

private theorem one_round (s : Image) (own : amplifyCode.Installed s)
    (resources : ResourceBounds s.prices s.base) (call : s.CallAt .round) (keep : s.CallAt .roundUpdate)
    (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .amplify)
    (L : ℕ) (hl : s.limit ≤ L) (F : HProp) (left : ℕ) (ln : left+1 ≤ a.n + 1) (m : MinSet a.B) :
    USim (s.prices.window a) L (lowered (body s))
      (LoopState s.prices a w F (left+1) m) (roundModel s.prices s.base.image.reduction a m)
      (LoopState s.prices a w F left) := by
  let p := s.prices
  let r := s.base.image.reduction
  let law := (basicReportsFrom r a.B a.valid m).value.map BasicReportResult.minima
  let sets := law.map MinSet.S
  let first := budgeted (firstRoundOps p a) sets
  let rest := fun y => costed (keepOps p a) (liftMinima m law y)
  have firstVal : (basicReportsFrom r a.B a.valid m).value.map (fun out => out.minima.S) = sets := by
    simp only [sets,law,PMF.map_comp,Function.comp_def]
  have run := round_sim s own resources.valid call a w ok L hl F (by omega : 0 < left+1) ln m
  rw [firstVal] at run
  change USim (p.window a) L _ _ first _ at run
  by_cases sz : sized w a (treeDepth a.n+26) (payload p a)
  · have tail (y : Finset (Vec a.n)) (hy : y ∈ first.value.support) :
        USim (p.window a) L
          (lowered (.seq (s.invoke .roundUpdate (by decide) s.candidateText) (s.part .roundNext)))
          (afterRound p a w F (left+1) y) (rest y) (LoopState p a w F left) := by
      have h : y ∈ sets.support := by rwa [show first.value = sets from budgeted_value _ _] at hy
      have sim := keep_sim s own keep a w L hl F ok sz left ln (liftMinima m law y)
      change USim (p.window a) L _ _ (rest y) _ at sim
      rw [liftMinima_set (m := m) h] at sim
      exact sim
    refine USim.budget (USim.bind run (fun _ _ _ h h' => afterRound_unique h h') tail) ?_ ?_
    · change (first.bind rest).value = law
      rw [Comp.value_bind,show first.value = sets from budgeted_value _ _]
      simp only [rest,costed_value,sets,PMF.bind_map]
      apply Eq.trans _ (PMF.bind_pure law)
      exact bind_congr_support law _ _ (fun x hx => congrArg PMF.pure (liftMinima_eq hx))
    · have bill := Comp.opsLe_bind (c := first) (f := rest) (budgeted_ops _ _)
        (fun y _ => Comp.opsLe_pay_pure (keepOps p a) (liftMinima m law y))
      exact fun y hy => (bill y hy).trans (count_charge p a)
  · exact ⟨0,fun st h _ => (sz (holds_left (holds_left h.1)).choose_spec.1).elim⟩

/-- The complete amplification export, using precisely the two frozen site
contracts. -/
def amplifyExport : AmplifyExport := amplifyExportOfRound ⟨one_round⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
