import LinftySVP.Layered.Enumeration.Impl.Amplify.Budget

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm LinftySVP.Layered.Main Main.Model

def roundBodyCost (p : Prices) (a : Input) := p.roundFee a + iterationGlue a - 3

def roundModel (p : Prices) (r : Reduction) (a : Input) (m : MinSet a.B) : Comp (MinSet a.B) :=
  budgeted (roundBodyCost p a) ((basicReportsFrom r a.B a.valid m).value.map BasicReportResult.minima)

def loopModel (p : Prices) (r : Reduction) (a : Input) : ℕ → MinSet a.B → Comp (MinSet a.B)
  | 0, m => costed 3 m
  | k+1, m => Comp.pay 3 ((roundModel p r a m).bind (loopModel p r a k))

theorem loopModel_ops (p : Prices) (r : Reduction) (a : Input) (k : ℕ)
    (m : MinSet a.B) : (loopModel p r a k m).OpsLe (k*(p.roundFee a + iterationGlue a)+3) := by
  induction k generalizing m with
  | zero => simpa only [Nat.zero_mul,Nat.zero_add,loopModel,costed] using Comp.opsLe_pay_pure 3 m
  | succ k ih =>
    have e : (k+1)*(p.roundFee a+iterationGlue a)+3 =
        3 + (roundBodyCost p a+(k*(p.roundFee a+iterationGlue a)+3)) := by
      rw [Nat.add_mul,one_mul]
      unfold roundBodyCost iterationGlue
      omega
    rw [e]
    rw [loopModel]
    exact Comp.opsLe_pay _ (Comp.opsLe_bind (budgeted_ops _ _) (fun y _ => ih y))

private theorem loopModel_last (p : Prices) (r : Reduction) (a : Input) (k : ℕ) (m : MinSet a.B) :
    (loopModel p r a (k+1) m).value =
      (loopModel p r a k m).value.bind (fun x => (roundModel p r a x).value) := by
  induction k generalizing m with
  | zero => simp [loopModel,Comp.value_bind,PMF.pure_bind,costed_value]
  | succ k ih =>
    have unroll (j : ℕ) (y : MinSet a.B) :
        (loopModel p r a (j+1) y).value =
          (roundModel p r a y).value.bind (fun z => (loopModel p r a j z).value) := by
      rw [loopModel,Comp.value_pay,Comp.value_bind]
    rw [unroll (k+1) m,unroll k m,PMF.bind_bind]
    congr 1
    funext y
    exact ih y

theorem loopModel_value (p : Prices) (r : Reduction) (a : Input) (k : ℕ) :
    (loopModel p r a k (.seed (initial a.B a.valid))).value =
      (collectRounds r a k).value.map Prod.fst := by
  induction k with
  | zero => simp [loopModel,collectRounds,costed_value,PMF.pure_map]
  | succ k ih =>
    rw [loopModel_last,ih,PMF.bind_map,collectRounds,Comp.value_bind,PMF.map_bind]
    congr 1
    funext prev
    simp only [Function.comp_apply,roundModel,budgeted_value,value_mapC,PMF.map_comp]
    rfl

def amplifyModel (p : Prices) (r : Reduction) (a : Input) : Comp (Finset (Vec a.n)) :=
  (costed 4 (MinSet.seed (initial a.B a.valid))).bind fun m =>
    (loopModel p r a (a.n + 1) m).bind fun out => costed 65 out.S

theorem amplifyModel_ops (p : Prices) (r : Reduction) (a : Input)
    (paid : Covers p amplifyNeed) :
    (amplifyModel p r a).OpsLe ((a.n + 2)*p.roundFee a) := by
  have base := Comp.opsLe_bind (Comp.opsLe_pay_pure 4 (MinSet.seed (initial a.B a.valid)))
    (fun (m : MinSet a.B) _ => Comp.opsLe_bind (loopModel_ops p r a (a.n + 1) m)
      (fun out _ => Comp.opsLe_pay_pure 65 out.S))
  have end' := amplifyFee_covers p a paid
  intro x hx
  have cost := base x hx
  omega

theorem amplifyModel_value (p : Prices) (r : Reduction) (a : Input) :
    (amplifyModel p r a).value =
      (collectRounds r a (a.n + 1)).value.map (fun u => u.1.S) := by
  simp only [amplifyModel,Comp.value_bind,costed_value,PMF.pure_bind,loopModel_value,
    PMF.bind_map,PMF.map,PMF.bind_bind,PMF.pure_bind,Function.comp_def]

end LinftySVP.Layered.Enumeration.Impl.Amplify
