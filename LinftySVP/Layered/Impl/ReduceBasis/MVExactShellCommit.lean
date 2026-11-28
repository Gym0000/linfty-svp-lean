import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellQuery
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitLedgerV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private resume_small patch_small from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallCommitV5
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy
set_option maxHeartbeats 1200000

private theorem resumeIn (w : Window) (fp : ℕ) (hf : 257 < fp) (fh : fp < w.hi) :
    Top.PRule w (code (block SlideAsk.resumeOps)) {14,150} [reg 19 fp] [reg 14 fp] 2 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (resume_small fp) rfl)
  intro u h
  have base := (scalar_holds ..).mp h.1
  let os : Ops := [.const 150 0,.add 14 19 150]
  refine ⟨_,_,Steps.block os ?_⟩
  simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,base]
  window_close

private theorem patchIn (w : Window) (rp bp : ℕ) (hr : 257 < rp) (room : rp+2 < w.hi) (word : bp < w.hi) :
    Top.PRule w (block SlideDurable.patchOps) {140,142,rp+2}
      [reg 140 rp,reg 141 bp] [field rp 2 bp] 3 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (patch_small rp bp) rfl)
  intro u h
  have b := (scalar_holds ..).mp h.2.1
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [SlideDurable.patchOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
    memoryAddresses,operands,Finsupp.update_apply,((scalar_holds ..).mp h.1),b,(by omega)]
  window_close

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold askSaved; glue_read_fields); (· decide)))
private theorem loadsIn (w : Window) (fp : ℕ) (hf : 257 < fp) (room : fp+96 ≤ w.hi) :
    Top.PRule w (code (seqs (loads 88))) {15,16,17,18,19,24,155} (reg 14 fp::askSaved fp) (initialControls fp) 18 := by
  change Top.PRule w (seqs [readParent 88 15,readParent 89 16,readParent 90 17,readParent 91 18,
    readParent 92 19,readParent 93 24]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ (by decide)
  adv₂ (read_parent_in w fp 88 0 15 hf (by omega) (Nat.zero_le _))
  adv₂ (read_parent_in w fp 89 0 16 hf (by omega) (Nat.zero_le _))
  adv₂ (read_parent_in w fp 90 0 17 hf (by omega) (Nat.zero_le _))
  adv₂ (read_parent_in w fp 91 0 18 hf (by omega) (Nat.zero_le _))
  adv₂ (read_parent_in w fp 92 0 19 hf (by omega) (Nat.zero_le _))
  adv₂ (read_parent_in w fp 93 0 24 hf (by omega) (Nat.zero_le _))
  exact Top.finishP (by unfold initialControls; glue_read_fields)
local macro "commit_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; simp [collectWrites,show ctl=256 from rfl] <;> omega)
    | (apply park_plane; intro i lo hi; simp [collectWrites,show ctl=256 from rfl]; omega)))

local macro "commit_sub" : tactic => `(tactic|
  (intro i h; simp [commitWrites,Face.bankArea,collectWrites,show ctl=256 from rfl] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold commitArgs initialControls; commit_reads); (· commit_sub)))
private theorem parentCommitIn (w : Window) (fp rp m d old pk fee peak : ℕ) (hf : 257 < fp) (fresh : fp+96 ≤ rp)
    (mh : m < w.hi) (dh : d < w.hi) (room : askWork rp m d < w.hi)
    (bill : (old+fee).size ≤ (w.env 0).width) (wide : (max pk peak).size ≤ (w.env 0).width) :
    Top.PRule w (code (seqs (SlideAsk.returnTexts 0 55 21))) (commitWrites fp rp)
      (commitArgs fp rp m d old pk fee peak) (commitResult fp rp m d old pk fee peak) 87 := by
  have endAt : rp+5+d+2*(m*d) < w.hi := by unfold askWork at room; omega
  change Top.PRule w (seqs [code (block SlideAsk.resumeOps),code (seqs (loads 88)),code (SlideWorkspace.collect 12 13),
    readParent 14 140,readParent 51 141,block SlideDurable.patchOps,code (SlideWorkspace.twoWords 53 0 55),
    code (SlideWorkspace.addSlot 15 51 53),code (SlideWorkspace.offset 14 14 5),code (SlideWorkspace.offset 16 16 1),
    code (SlideWorkspace.move 21 52) ]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 2+(18+(15+(3+(3+(3+(11+(10+(8+(8+(6+0))))))))))) ?_ (by decide)
  apply Top.advanceP (resumeIn w fp hf (by omega))
  · unfold commitArgs; commit_reads
  · commit_sub
  apply Top.advanceP (loadsIn w fp hf (by omega))
  · unfold commitArgs askSaved; commit_reads
  · commit_sub
  adv (glueCollect w fp old pk fee peak hf (by omega) bill wide)
  adv (read_parent_in w fp 14 rp 140 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in w fp 51 (rp+5+d) 141 hf (by omega) (Top.bitsBelow (by omega)))
  apply Top.advanceP (patchIn w rp (rp+5+d) (by omega) (by omega) (by omega))
  · commit_reads
  · commit_sub
  adv (glueTwo w fp 53 0 55 m d hf (by omega) (by omega) (by omega) mh dh (by omega))
  adv (glueFieldArithmetic w false fp 15 51 53 (rp+5+d) (2*(m*d)) hf (by omega) (by omega) (by omega) (by omega) (by omega) endAt)
  adv (visitOffsetIn w fp 14 14 rp 5 hf (by omega) (by omega) (by omega))
  adv (visitOffsetIn w fp 16 16 0 1 hf (by omega) (by omega) (by omega))
  adv (glueMove w fp 21 52 (rp+5) hf (by omega) (by omega) (Top.abBelow (by omega)))
  have endPos : rp+5+d+2*(m*d)=askWork rp m d := by unfold askWork; omega
  exact Top.finishP (by unfold commitResult initialControls; rw [←endPos]; commit_reads)

local macro "kept_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [queryAfterWrites,smallCopyWrites,MV.cursors,SlideQuery.copyWrites,
    SlideQuery.setupCells,numericalBank,SlideQuery.recordCells,Face.bankArea,RegisterBounds.holes,
    smallCommitChanges,commitWrites,show ctl=256 from rfl] at * <;> omega))
local macro "kept_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; kept_bounds)
    | (apply parkCoeff; intro i lo hi; kept_bounds)
    | (apply park_plane; intro i lo hi; kept_bounds)))

/-- The post-call copy reads the borrowed vector within the dense basic arena.
The caller then commits the same query's record, ledger, count and new cursor. -/
theorem shell_small_commit {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j < d) (small : d-j<4) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let cur := visitWork p B j
    let D := visitDual B j
    ExecutesIn w smallQueryRest (smallAfterBasic D fp cur (visitOldOps B j) (visitOldPeak B j)) := by
  intro fp cur D
  let r := d-j
  let q := askWork cur m r
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  let s := query (@basicMV) D
  have hf : 257 < fp := by dsimp only [fp]; omega
  have frame := visit_frame_room p B hp ad hj
  have fresh : fp+96 ≤ cur := frame.1.trans ((Nat.le_add_right ..).trans frame.2.1)
  have child : childRun D=s := ite_eq_left small
  have fee := shell_visit_work B hj
  change _+_+(childRun D).work≤(exactMV B).work at fee
  rw [child] at fee
  have budget := fit.2
  change reserveWords m d (width B)+_+2≤(w.env 0).width at budget
  have qw : s.work.size≤(w.env 0).width :=
    (reserve_work_bits B ad (show s.work≤(exactMV B).work by omega)).trans (by omega)
  have total := (Nat.le_mul_of_pos_left _ (by omega)).trans (reserve_visit_operands B ad hj)
  have data : width D+zwidth (childRun D).out ≤ visitOperandBits B j := by
    dsimp only [visitOperandBits,D]; omega
  rw [child,(SlideOracle.query_fields (@basicMV) D).1] at data
  obtain ⟨bill,peak⟩ := shell_arm_ledger_words ad hj fit child
  have space : q+64*2^r*(m+r+2)^2 ≤ w.hi := (shell_basic_space p B hp ad hj).trans fit.1
  have arena : (Mapped.basicArea q m r).hi ≤ w.hi := (SlideOracleV2.basic_heap_bound q m r).trans space
  obtain ⟨pack,_,dims⟩ := shortBasicVisitRoom D q
  have dim : m+2*r < w.hi := dims.trans_le space
  have gap : cur+5+r ≤ q := by dsimp only [q,askWork]; omega
  have order := (Mapped.basicRoom q m r (by omega)).basisEnd
  change q+2*(m*r)+2*(m*r) ≤ Mapped.frame q m r at order
  have hi : q+2*(m*r) < w.hi := by
    have h := pack.trans_le space
    change Mapped.frame q m r+2+3*r+2*(m*r) < w.hi at h
    omega
  have queryIn := shellQueryIn w D fp cur q (by omega) gap (by omega) (by omega) (by omega) hi arena qw
    (by omega) (by omega)
  have final := parentCommitIn w fp cur m r old pk s.localOps s.peak hf fresh (by omega) (by omega) (by omega) bill peak
  intro u input
  obtain ⟨args,carry⟩ := (known_append ..).mp input.1
  obtain ⟨v,k,st,_,fr,recorded⟩ := queryIn u ⟨args,input.2⟩
  have stable : Known (callFrame D fp cur old pk) v := by
    apply transport _ fr carry
    simp only [callFrame,askSaved,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first
      | (apply (park_scalar ..).mpr; kept_bounds)
      | (apply park_plane; intro i lo hi; kept_bounds)
  let history : Journal := .entry (recordedArgs D fp cur q++callFrame D fp cur old pk)
  have state : history.At v := fun x hx => known_of_mem ((known_append ..).mpr ⟨recorded,stable⟩) hx
  have argsAtCommit := Journal.read state (xs := commitArgs fp cur m r old pk s.localOps s.peak) (by
    dsimp only [history,commitArgs,recordedArgs,callFrame,askSaved,s]; kept_reads)
  obtain ⟨z,n,last,_,_,res⟩ := final v argsAtCommit
  have base : Known [reg 14 fp,field fp 16 1] z := by
    obtain ⟨regs,slots⟩ := (known_append ..).mp res
    exact ⟨regs.1,slots.2.2.2.2.1,trivial⟩
  obtain ⟨y,l,move,_⟩ := glueMove w fp 75 16 1 hf (by omega) (by omega) (Top.abBelow (by omega)) z base
  exact ⟨y,_,st.seq (last.seq (move.seq (Steps.skip w y)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
