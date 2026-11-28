import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitScalarsV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "commit_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega))
local macro "commit_sub" : tactic => `(tactic| (intro i h; simp [closeWrites] at h ⊢; omega))

private theorem write_park_in (w : Window) (node off n : ℕ) (r : R) (nr : r.val≠155)
    (hn : 257<node) (slot : node+off<w.hi) (word : n<w.hi) :
    Top.PRule w (writePark off r) {155,node+off} [reg 151 node,reg r.val n] [field node off n] 3 := by
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨ptr,wordAt⟩ := h
  have loc : ((node:ℤ)+off).toNat=node+off := by omega
  let os : Ops := [.const 155 off,.add 155 151 155,.store 155 r]
  refine ⟨evalBlock os u,3,Steps.block os ?_,le_rfl,evalBlock_frame ?_,?_⟩
  · simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,ptr,wordAt,loc,nr]
    window_close
  · simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,ptr,loc]
  · simp [os,known_cons,field,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,wordAt,nr,loc]

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· commit_reads); (· commit_sub)))
private theorem field_to_heap_in (w : Window) (fp node off s n : ℕ) (hf : 257<fp) (hn : 257<node)
    (inside : fp+s<w.hi) (cell : node+off<w.hi) (word : n<w.hi) :
    Top.PRule w (code (ConditionProgram.fieldTo off s)) {152,155,node+off}
      [reg 14 fp,reg 151 node,field fp s n] [field node off n] 6 := by
  change Top.PRule w (.seq (readParent s 152) (writePark off 152)) _ _ _ _
  apply Top.beginP
  stp Top.advanceP (g := 3) (read_parent_in w fp s n 152 hf inside (Top.bitsBelow word))
  stp Top.lastP (write_park_in w node off n 152 (by decide) hn cell word)
  · commit_reads

private theorem add_count_in (w : Window) (fp old n : ℕ) (hf : 257<fp) (inside : fp+96≤w.hi)
    (total : old+n<w.hi) :
    Top.PRule w (code (SlideWorkspace.addSlot 58 58 75)) {152,153,155,fp+58}
      [reg 14 fp,field fp 58 old,field fp 75 n] [field fp 58 (old+n)] 10 := by
  change Top.PRule w (seqs [readParent 58 152,readParent 75 153,op (.add 152 152 153),writeParent 58 152]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by decide)
  stp Top.advanceP (read_parent_in w fp 58 old 152 hf (by omega) (Top.bitsBelow (by omega)))
  stp Top.advanceP (read_parent_in w fp 75 n 153 hf (by omega) (Top.bitsBelow (by omega)))
  stp Top.advanceP (Top.sumP w old n (by omega) total)
  stp Top.advanceP (write_parent_in w fp 58 (old+n) 152 (by decide) hf (by omega) (Top.bitsBelow total))
  exact Top.finishP (by commit_reads)

theorem close_chunk_in (w : Window) (fp node dir old n : ℕ) (hf : 257<fp) (fresh : fp+96≤node)
    (free : node+3≤dir) (inside : dir<w.hi) (total : old+n<w.hi) :
    Top.PRule w (code ConditionProgram.closeChunk) (closeWrites fp node)
      [reg 14 fp,field fp 59 node,field fp 76 dir,field fp 75 n,field fp 58 old]
      [field node 1 dir,field node 2 n,field fp 58 (old+n)] 25 := by
  change Top.PRule w (seqs [readParent 59 151,code (ConditionProgram.fieldTo 1 76),
    code (ConditionProgram.fieldTo 2 75),code (SlideWorkspace.addSlot 58 58 75)]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(6+(6+(10+0)))) ?_ (by decide)
  stp Top.advanceP (read_parent_in w fp 59 node 151 hf (by omega) (Top.bitsBelow (by omega)))
  stp Top.advanceP (field_to_heap_in w fp node 1 76 dir hf (by omega) (by omega) (by omega) inside)
  stp Top.advanceP (field_to_heap_in w fp node 2 75 n hf (by omega) (by omega) (by omega) (by omega))
  stp Top.advanceP (add_count_in w fp old n hf (by omega) total)
  exact Top.finishP (by commit_reads)

/-- A physical commit of this occurrence in the parent window. Counts and the
record directory are bounded at the next frontier, including all prior visits. -/
theorem visit_commit_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let l := visitLayouts B fp j
    let c := visitChunk (visitDual B j) l.cursor (visitWork p B j)
    Top.PFrag w (code ConditionProgram.closeChunk) (closeWrites fp c.node)
      (fun u => branchReport fp c u ∧ pendingChunk fp c.node l.chunks u) (committedChunk fp c l.chunks) 25 := by
  intro fp l c
  have hf : 257<fp := by dsimp [fp]; omega
  have prev := visitLayouts_ok B fp j hj.le
  have now := visitLayouts_ok B fp (j+1) (by omega)
  have ordered : ClosedChunk.Ordered (firstScratch fp d) (c::l.chunks) := now.ordered
  have floor : fp+96≤firstScratch fp d := Nat.le_add_right .. 
  have room := reserve_frontier_room p B ad hp (j := j+1) (by omega)
  change c.stop+5*(conditionPrefix B (j+1)).calls.length+10*reserveSlice m d (width B) ≤ reserveTop p B at room
  have height : reserveTop p B ≤ w.hi := fit.1
  have tail := reserve_slice_seven m d (width B)
  have lim := ordered.2.2.2
  have hist := congrArg List.length prev.history
  have records := congrArg List.length (visit_calls B hj)
  rw [List.length_append] at records
  have total : (chunkQueries (ClosedChunk.order l.chunks)).length+c.queries.length<w.hi := by
    change (chunkQueries (ClosedChunk.order l.chunks)).length=(conditionPrefix B j).calls.length at hist
    omega
  intro u h
  obtain ⟨⟨fields,packed⟩,parent,count,null,chain⟩ := h
  let args := [reg 14 fp,field fp 59 c.node,field fp 76 c.directory,field fp 75 c.queries.length,
    field fp 58 (chunkQueries (ClosedChunk.order l.chunks)).length]
  have entry : Known args u := ⟨fields.1,(scalar_holds ..).mpr parent,fields.2.2.1,fields.2.1,
    (scalar_holds ..).mpr count,trivial⟩
  have go := close_chunk_in w fp c.node c.directory _ c.queries.length hf (floor.trans ordered.2.1)
    lim.1 (by omega) total u entry
  obtain ⟨v,k,st,bill,fr,_⟩ := go
  obtain ⟨a,ref⟩ := ClosedChunk.close_history fp (firstScratch fp d) l.chunks c hf floor ordered
  obtain ⟨v',_,other,_,_,doneState⟩ := ref a.window a.fits_window u ⟨entry,chain,null,packed⟩
  exact ⟨v,k,st,bill,fr,(uniqueMemory st other).symm ▸ doneState⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
