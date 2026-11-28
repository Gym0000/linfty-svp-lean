import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelConsumer
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxRecDepth 18000

/-- The two short phases, for the basic provider derived from this same endpoint. -/
abbrev FinalShortPhases {R} (ep : UniformPreparedSpec.Endpoint R) : Prop :=
  ∀ {m r} (D : Mat m r), 4 ≤ r → SlideOracleV2.Admissible D → ∀ (child : ℕ) (high : 257 < child),
    ShortFuelPhases (basic_of_endpoint ep) D child high

/-- The receiver restores the parked controls and publishes the result while framing
the borrowed coefficient plane and durable directory returned by the child. -/
private theorem receive_saved {m r} (D : Mat m r) (fp cur old pk : ℕ) (saved : Fin 7 → ℤ)
    (hf : 257 < fp) (hc : fp+96 ≤ cur) (ret : saved 0 = (fp : ℤ)) :
    Paid (code ConditionProgram.receiveChild) (receiveHeadWrites ∪ restoreWrites ∪ receiveWrites fp)
      (largeReturnInput D fp cur old pk saved) (longResult D fp cur old pk saved) 66 := by
  let child := cur+7
  let dst := SlidePort.outputBase child m r
  let s := shortVia (@basicMV) D (half r)
  have rx := receive_uniform fp cur old pk s.localOps s.peak dst s.calls.length
    (SlidePort.descBase child m r) (SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia)
    saved hf (by omega) ret
  apply SlideInstall.keepPaid rx (Finset.Subset.refl _) (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩)
  intro u v h frame received
  have dest : child ≤ dst := by
    simp [dst, SlidePort.outputBase, SlidePort.coeffBase, SlidePort.changeBase, SlidePort.basisBase]; omega
  have same (i : ℕ) (hi : child ≤ i) : v i = u i := by
    apply frame
    dsimp only [child] at hi
    simp [receiveHeadWrites, restoreWrites, receiveWrites, show ctl=256 from rfl]; omega
  exact ⟨received.1, received.2, fun i => (same (dst+i.val) (by omega)).trans (h.1.2.1 i),
    DurableDir.keep h.1.2.2 (fun i lo _ => same i lo)⟩

/-- Execute the four blocks of the long-call text in the parent window. -/
theorem large_arm_in_reserve₂ {R} (ep : UniformPreparedSpec.Endpoint R) (short : FinalShortPhases ep)
    {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j < d) (large : 4 ≤ d-j) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (src old pk : ℕ) (saved : Fin 7 → ℤ) :
    let fp := p+2*m*d
    let D := visitDual B j
    let cur := visitWork p B j
    saved 0 = (fp : ℤ) → Buffer fp cur src (2*(m*(d-j))) → LargeVisitShell w D fp cur src old pk saved →
    Top.PFrag w (code (ConditionProgram.longCall Mapped.basicCode)) (longBranchArea D fp cur)
      (Known (longArgs D fp cur src old pk saved)) (longResult D fp cur old pk saved) (largeArmFee D) := by
  intro fp D cur ret buf shell u args
  let child := cur+7
  have hf : 257 < fp := by dsimp [fp]; omega
  obtain ⟨node, work, _, _⟩ := visit_frame_room p B hp ad hj
  have above : fp+96 ≤ cur := node.trans ((Nat.le_add_right ..).trans work)
  have admissible := visit_admissible B ad hj
  obtain ⟨x, i, prepare, bill₁, fr₁, mid⟩ := Kern2.paidP
    (long_opening D fp cur src old pk saved hf above buf admissible) shell.prepare u args
  obtain ⟨y, k, call, bill₂, fr₂, out⟩ := short_saved_at_reserve_of_fuel_phases ep B ad p hp hj large w fit
    (short D large admissible child (by (dsimp only [child]; omega))) x mid.1
  change SameOutside (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top) x y at fr₂
  have ready : largeReturnInput D fp cur old pk saved y := by
    refine ⟨out, ?_, transport ?_ fr₂ mid.2.2⟩
    · intro a
      have := a.isLt
      exact (fr₂ _ (by simp [Face.bankArea, child]; omega)).trans (mid.2.1 a)
    · simp only [parentReturnFields, safe_cons, safe_nil, and_true, field, park_scalar]
      simp [Face.bankArea, child]; omega
  obtain ⟨v, n, receive, bill₃, fr₃, result⟩ :=
    Kern2.paidP (receive_saved D fp cur old pk saved hf above ret) shell.receive y ready
  have afterCall : SameOutside (afterShortWrites fp child (shortBudget child D).top) x v :=
    (fr₂.mono Finset.subset_union_left).trans (fr₃.mono Finset.subset_union_right)
  refine ⟨v, _, Grid.Link.steps ?_ (prepare.seq (call.seq (receive.seq (Steps.skip w v)))),
    Nat.add_le_add bill₁ (Nat.add_le_add bill₂ bill₃),
    (fr₁.mono Finset.subset_union_left).trans (afterCall.mono Finset.subset_union_right), result⟩
  change Grid.Link.Equiv (.seq (.seq _ _) (.seq _ (.seq _ .skip))) (seqs [_,_,_,_])
  intro pc
  simp only [seqs, List.foldr_cons, List.foldr_nil, Grid.Link.fragment_seq, Grid.Link.size_seq,
    List.append_assoc, Nat.add_assoc]
  rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
