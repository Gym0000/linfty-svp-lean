import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRouteStateV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueLinear
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFirstFeeV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactConcreteVisitsV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private half_regs from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallEntryV4

section
set_option hygiene false in local macro "adv " t:term : tactic => `(tactic| (apply Top.advanceP $t; (· nat_reads); (· nat_writes)))
set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· nat_reads); (· intro i h; simp [routeWrites] at h ⊢; omega)))
theorem visit_route_head_in (w : Window) (fp r : ℕ) (hf : 257<fp) (slots : fp+96≤w.hi) (rank : r+1<w.hi) :
    Top.PRule w (code (seqs routeHead)) (routeWrites fp) [reg 14 fp,field fp 55 r]
      [field fp 5 (half r),reg 161 r,scalar 150 ((r:ℤ)-3)] 15 := by
  let os : Ops := [.const 153 1,.add 152 152 153,.const 153 2,.ediv 152 152 153]
  have halved : Top.PRule w (block os) {152,153} [reg 152 r] [reg 152 (half r)] 4 := by
    apply Kern2.paidP (SlideStraightCost.paid (half_regs r) (show _=some 4 from rfl))
    intro u h
    refine ⟨_,_,Steps.block os ?_⟩
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,((scalar_holds ..).mp h.1)]
    window_close
  have halfRun : Top.PRule w (code ConditionProgram.halfRank) {152,153,155,fp+5} [reg 14 fp,field fp 55 r]
      [field fp 5 (half r)] 10 := by
    change Top.PRule w (seqs [readParent 55 152,block os,writeParent 5 152]) _ _ _ _
    apply Top.beginP
    refine Top.PFrag.fee (f := 3+(4+(3+0))) ?_ (by decide)
    adv (read_parent_in w fp 55 r 152 hf (by omega) (Top.bitsBelow (by omega)))
    adv halved
    adv (write_parent_in w fp 5 (half r) 152 (by decide) hf (by omega) (Top.bitsBelow (by unfold half; omega)))
    exact Top.finishP (by nat_reads)
  have flag : Top.PRule w (block Condition.routeOps) {150} [reg 161 r] [scalar 150 ((r:ℤ)-3)] 2 := by
    intro u h
    have rd : u 161=(r:ℤ) := (scalar_holds ..).mp h.1
    refine ⟨evalBlock Condition.routeOps u,2,Steps.block _ ?_,le_rfl,evalBlock_frame ?_,?_⟩
    · simp [Condition.routeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,rd]
      window_close
    · simp [Condition.routeOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
    · simp [known_cons,scalar_holds,Condition.routeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rd]
  change Top.PRule w (seqs [code ConditionProgram.halfRank,readParent 55 161,block Condition.routeOps]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 10+(3+(2+0))) ?_ (by decide)
  adv₂ halfRun
  adv₂ (read_parent_in w fp 55 r 161 hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ flag
  exact Top.finishP (by nat_reads)
end

local macro "route_sets" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [parentFeeWrites,termWrites,ledgerChanges,routeWrites,
    numericalBank,Face.bankArea,RegisterBounds.holes,visitPlanesAt,iterationPlanes] <;> omega))

theorem visit_route_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    Top.PFrag w (code (seqs routeParts)) (visitArea p B)
      (afterVisitProjection p B j) (VisitGate p B j) (visitRouteFee p B j) := by
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let r := d-j
  let floor := firstScratch fp d
  let a := visitPlanesAt p B j
  have flo : fp+96≤floor := Nat.le_add_right ..
  have ok := visitLayouts_ok B fp j hj.le
  have base : floor≤visitNode p B j := ok.cursor
  have cap := visit_frame_room p B hp ad hj
  have height : reserveTop p B≤w.hi := fit.1
  have bound : r+1<w.hi := by
    have sq := Nat.le_mul_self d
    change fp+96+2*(d*d) ≤ visitNode p B j at base
    dsimp only [r]; omega
  have dualLow : fp+96 ≤ (visitPlanesAt p B j).dual := by
    dsimp only [visitPlanesAt,iterationPlanes]; omega
  have keep (E : Finset ℕ) (h : E=parentFeeWrites fp ∨ E=routeWrites fp) : Safe E (visitGateData p B j) := by
    simp only [visitGateData,initialControls,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    rcases h with rfl|rfl
    all_goals repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
    all_goals dsimp only [fp] at *; route_sets
  have inc (E : Finset ℕ) (h : E=parentFeeWrites fp ∨ E=routeWrites fp) : E⊆visitArea p B := by
    rcases h with rfl|rfl
    all_goals intro i hi; change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
    all_goals simp [parentFeeWrites,termWrites,ledgerChanges,routeWrites,numericalBank,Face.bankArea] at hi ⊢; omega
  intro u input
  obtain ⟨headers,carry⟩ := (known_append ..).mp (projected_route_words p B hp hj input)
  obtain ⟨z,k,st,bill,f₁,meter⟩ := visit_first_fee_in p B hp ad hj w fit u headers
  have stable := transport (keep _ (Or.inl rfl)) f₁ carry
  have regs : Known [reg 14 fp,field fp 55 r] z := by
    apply known_of_subset _ stable
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [visitGateData,initialControls,fp,r]
  obtain ⟨v,i,test,charge,f₂,route⟩ := visit_route_head_in w fp r (by (dsimp [fp]; omega)) (by omega) bound z regs
  have carry' := transport (keep _ (Or.inr rfl)) f₂ stable
  have keepMeter : Safe (routeWrites fp) [field fp 12 (visitOldOps B j),field fp 13 (visitOldPeak B j)] := by
    simp [safe_cons,safe_nil,field,park_scalar,routeWrites]; omega
  have measured := transport keepMeter f₂ meter
  have saved : savedRegisters (visitSaved fp)=initialControls fp := rfl
  have args : Known (visitArmInput p B j) v := by
    change Known (initialControls fp ++ [field fp 0 m,field fp 55 r,field fp 20 a.dual,
      field fp 11 a.stop,field fp 40 0,field fp 72 3,field fp 74 5,SlideMemory.basis a.dual (visitDual B j)]) v at carry'
    obtain ⟨ctrl,rows,rank,src,cur,zero,three,five,mat,_⟩ := (known_append ..).mp carry'
    by_cases small : d-j<4
    · simp only [visitArmInput,small,ite_true]
      exact (known_append ..).mpr ⟨(known_append ..).mpr ⟨ctrl,rows,rank,src,cur,mat,trivial⟩,measured⟩
    · simp only [visitArmInput,small,ite_false]
      change Known ((canonicalInputs (visitDual B j) fp _ _ ++ [field fp 40 0,field fp 12 _,field fp 13 _])++
        savedRegisters (visitSaved fp)) v
      rw [saved]
      exact (known_append ..).mpr ⟨(known_append ..).mpr
        ⟨⟨ctrl.1,rows,rank,src,route.1,cur,three,five,mat,trivial⟩,zero,measured⟩,ctrl⟩
  have pending := projected_pending_chunk p B hp hj input
  have kept (x : ℕ) (pos : x=fp+58 ∨ x=fp+59 ∨ floor ≤ x) : v x=u x := by
    exact (f₂ x (by route_sets)).trans (f₁ x (by route_sets))
  have updated : pendingChunk fp l.cursor l.chunks v :=
    ⟨(kept _ (Or.inr (Or.inl rfl))).trans pending.1,(kept _ (Or.inl rfl)).trans pending.2.1,
      (kept _ (Or.inr (Or.inr base))).trans pending.2.2.1,
      ClosedChunk.keep ok.ordered pending.2.2.2 (fun x lo _ => kept x (Or.inr (Or.inr lo)))⟩
  refine ⟨v,k+i,st.seq test,Nat.add_le_add bill charge,(f₁.mono (inc _ (Or.inl rfl))).trans
    (f₂.mono (inc _ (Or.inr rfl))),?_,args,updated⟩
  exact (scalar_holds ..).mp route.2.2.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
