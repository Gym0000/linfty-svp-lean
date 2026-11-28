import LinftySVP.Layered.Impl.ReduceBasis.MVExactCommittedV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
namespace ClosedChunk

@[simp] theorem queries_cons (c : ClosedChunk) (cs : List ClosedChunk) :
    chunkQueries (order (c::cs))=chunkQueries (order cs)++c.queries := by
  simp [chunkQueries,order]

/-- The branch supplies a bounded record area for the new chunk. Closing it
commits the directory and count, retains the earlier links, and updates the
total to the length of the chronological query log. -/
theorem close_history (fp floor : ℕ) (cs : List ClosedChunk) (c : ClosedChunk) (hf : 257<fp)
    (flo : fp+96 ≤ floor) (ord : Ordered floor (c::cs)) :
    let old := (chunkQueries (order cs)).length
    let n := c.queries.length
    Paid (code ConditionProgram.closeChunk) (closeWrites fp c.node)
      (fun u => SlideMemory.Known [reg 14 fp,field fp 59 c.node,field fp 76 c.directory,field fp 75 n,
        field fp 58 old] u ∧ Stored c.node cs u ∧ u c.node=0 ∧ DurableDir (c.node+3) c.stop c.directory c.queries u)
      (fun v => Stored 0 (c::cs) v ∧ v (fp+58)=((chunkQueries (order (c::cs))).length : ℤ)) 25 := by
  intro old n
  obtain ⟨ordOld,lo,gap,lDir,rDir⟩ := ord
  apply SlideInstall.keepPaid (close_chunk_uniform fp c.node c.directory old n hf (flo.trans lo)) (fun _ => id)
    (fun _ h => h.1)
  intro u v h fr out
  obtain ⟨prior,null,dir⟩ := h.2
  simp only [known_cons,known_nil,and_true,field,scalar_holds] at out
  obtain ⟨ds,ct,sum⟩ := out
  have same (i : ℕ) (low : floor ≤ i) (one : i≠c.node+1) (two : i≠c.node+2) : v i=u i := by
    apply fr
    simp [closeWrites]; omega
  refine ⟨⟨keep ordOld prior (fun i a b => same i a (by omega) (by omega)),?_,
    DurableDir.keep dir (fun i a _ => same i (by omega) (by omega) (by omega))⟩,?_⟩
  · simp [Chunk.words,SlideMemory.Known,field]
    exact ⟨(same _ lo (by omega) (by omega)).trans null,ds,ct⟩
  · simpa only [queries_cons,List.length_append,old,n] using sum

end ClosedChunk
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
