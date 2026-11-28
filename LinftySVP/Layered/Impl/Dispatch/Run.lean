import LinftySVP.Layered.Impl.Dispatch.Control

/-! Both branch proofs follow the frozen conditional and the invoked child.
Fuel is uniform over represented memories; refinement follows the same run
at every link limit. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls Compose

private theorem small_rank {s : Image} {a : Input} (cutoff : s.cutoff.value = 2)
    (hn : a.n < s.cutoff.value) : a.n = 1 := by
  have pos := a.valid.1
  omega

private theorem fits_small {a : Input} {w : Window}
    (fit : sized w a (treeDepth a.n+30) (seeded a)) :
    sized (Amplify.child a w) a (2 : ℕ) (wordsB a.B) :=
  (Site.smallSolver.layout (request a) .exactSmall w fit trivial).2.2.2

private theorem fits_large {a : Input} {w : Window}
    (fit : sized w a (treeDepth a.n+30) (seeded a)) :
    sized (Amplify.child a w) a (treeDepth a.n+26) (seeded a) :=
  (Site.largeSolver.layout (request a) .amplify w fit trivial).2.2.2

theorem dispatch_stops (s : Image) (own : Installed s) (cutoff : s.cutoff.value = 2)
    {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (large : s.CallAt r sm .largeSolver) (smallCall : s.CallAt r sm .smallSolver)
    {a : Input} {w : Window} (hp : s.available r (request a) w)
    (fit : sized w a (treeDepth a.n+30) (seeded a)) :
    ∃ K, Halts Main.ctl (lowered s.dispatchText) (s.port a w (request a)).entry K := by
  have fr := frame_of_ready fit
  rw [dispatch_eq s cutoff]
  by_cases hn : a.n < s.cutoff.value
  · obtain ⟨comp⟩ := small_comp s smallCall hp fit hn le_rfl
    refine ⟨testOps.length+(1+(prepareCost a+(comp.certificate.ceiling+receiveCost a))),?_⟩
    rintro t ⟨_,hs⟩ live
    obtain ⟨safe,afterTest,tag,_,_⟩ := test_ready (by (rw [sep_emp]; exact hs))
    refine prepend_stops testOps t live safe (fun u hu running => ?_)
    have pos : 0 < u.mem 5 := by rw [hu,tag]; omega
    let v := testState 5 (u.pc+(lowered (largeText s)).size+3) u
    have input : holds (ready a w ∗ emp) v.mem := by change holds _ u.mem; rwa [hu]
    obtain ⟨_,body⟩ := invoke_stops s fr (Request.exactSmall : Request a .exactSmall)
      (fits_small fit) (small := true) rfl (fun _ => small_rank cutoff hn) comp v input rfl
    rw [← invoke_small s own] at body
    exact ⟨_,Calls.StopsWithin.ifTrueTight (b := lowered (largeText s)) running pos body⟩
  · obtain ⟨comp⟩ := large_comp s large hp fit le_rfl
    refine ⟨testOps.length+(3+(prepareCost a+(comp.certificate.ceiling+receiveCost a))),?_⟩
    rintro t ⟨_,hs⟩ live
    obtain ⟨safe,afterTest,tag,_,_⟩ := test_ready (by (rw [sep_emp]; exact hs))
    refine prepend_stops testOps t live safe (fun u hu running => ?_)
    have neg : ¬0 < u.mem 5 := by rw [hu,tag]; omega
    let v := testState 5 (u.pc+(lowered (largeText s)).size+3) u
    have input : holds (ready a w ∗ emp) v.mem := by change holds _ u.mem; rwa [hu]
    obtain ⟨_,body⟩ := invoke_stops s fr (Request.amplify : Request a .amplify)
      (fits_large fit) (small := false) rfl (by intro e; cases e) comp v input rfl
    rw [← invoke_large s own] at body
    exact ⟨_,Calls.StopsWithin.ifFalseTight (a := lowered (smallText s)) running neg body⟩

theorem dispatch_sim (s : Image) (own : Installed s) (cutoff : s.cutoff.value = 2)
    {r : Reduction} {sm : SmallSolution s.cutoff.value} (hspec : SmallSpec sm)
    (large : s.CallAt r sm .largeSolver) (smallCall : s.CallAt r sm .smallSolver)
    {a : Input} {w : Window} (hp : s.available r (request a) w) {L : ℕ} (hl : s.limit ≤ L)
    {F : HProp} (t : State) (hs : holds (ready a w ∗ F) t.mem) (live : t.halted = false) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered s.dispatchText) t (solve r sm a.B a.valid)
      (fun v u => holds (candidateRep w a v ∗ F) u) := by
  have fit : sized w a (treeDepth a.n+30) (seeded a) := (holds_left hs).choose_spec.1
  have fr := frame_of_ready fit
  obtain ⟨safe,afterTest,tag,word,bankRoom⟩ := test_ready hs
  rw [dispatch_eq s cutoff]
  by_cases hn : a.n < s.cutoff.value
  · obtain ⟨comp⟩ := small_comp s smallCall hp fit hn hl
    let law := small sm a.B a.valid hn
    have inc v (hv : v ∈ law.value.support) : incumbent a v :=
      solve_norm r sm hspec a.B a.valid v (by rw [solve,dite_eq_left hn,Comp.value_pay]; exact hv)
    have branch (u : State) (hu : u.mem = evalBlock testOps t.mem) (running : u.halted = false) :
        Sim Main.ctl (w.unit L) L (w.env L) (lowered (branchText s)) u
          (Comp.pay 1 (Comp.pay (invokeCost a) law)) (fun v m => holds (candidateRep w a v ∗ F) m) := by
      have pos : 0 < u.mem 5 := by rw [hu,tag]; omega
      apply Sim.ifTrue (r := 5) running pos bankRoom (hu.symm ▸ word)
      intro v hm hv _
      rw [smallText,invoke_small s own]
      exact (invoke_run s fr (Request.exactSmall : Request a .exactSmall) (fits_small fit) (small := true)
        rfl (fun _ => small_rank cutoff hn) comp inc v (by rw [hm,hu]; exact afterTest) hv).1
    have h := prepend_sim testOps t live safe branch
    rw [Comp.pay_pay,Comp.pay_pay] at h
    rw [solve,dite_eq_left hn]
    change Sim _ _ _ _ _ _ (Comp.pay (overhead a.n a.S) law) _
    refine h.weaken (by simp only [Comp.value_pay]) (pay_mono ?_) (fun _ _ _ h => h)
    have paid := glue_budget a
    omega
  · obtain ⟨comp⟩ := large_comp s large hp fit hl
    let law := amplified r a.B a.valid
    have inc v (hv : v ∈ law.value.support) : incumbent a v :=
      repeated_norm r a.B a.valid _ v hv
    have branch (u : State) (hu : u.mem = evalBlock testOps t.mem) (running : u.halted = false) :
        Sim Main.ctl (w.unit L) L (w.env L) (lowered (branchText s)) u
          (Comp.pay 3 (Comp.pay (invokeCost a) law))
          (fun v m => ∃ x, holds (candidateRep w a v ∗ F) x ∧ m = x.update Main.ctl 1) := by
      have neg : ¬0 < u.mem 5 := by rw [hu,tag]; omega
      apply Sim.ifFalse (r := 5) running neg bankRoom (hu.symm ▸ word)
      intro v hm hv _
      rw [largeText,invoke_large s own]
      exact (invoke_run s fr (Request.amplify : Request a .amplify) (fits_large fit) (small := false)
        rfl (by intro e; cases e) comp inc v (by rw [hm,hu]; exact afterTest) hv).1
    have h := prepend_sim testOps t live safe branch
    rw [Comp.pay_pay,Comp.pay_pay] at h
    rw [solve,dite_eq_right hn]
    change Sim _ _ _ _ _ _ (Comp.pay (overhead a.n a.S) law) _
    have paid : testOps.length+3+invokeCost a ≤ overhead a.n a.S := by
      simpa only [Nat.add_assoc] using glue_budget a
    refine h.weaken (by simp only [Comp.value_pay]) (pay_mono paid) ?_
    rintro v _ _ ⟨x,hx,rfl⟩
    exact candidate_ctl hx

end LinftySVP.Layered.Main.Impl.Dispatch
