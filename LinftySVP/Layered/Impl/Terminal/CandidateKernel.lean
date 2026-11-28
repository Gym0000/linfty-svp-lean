import LinftySVP.Layered.Impl.Terminal.CandidateWindow

/-! The installed C2 membership kernel terminates for every rational
proposal. The numerator/denominator bounds refer to the actual payload,
and its stopping bound is the owner's dimension-only core fee. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Candidate Candidate.IntegerPreimage
open scoped Classical
open private Path MatrixAt VectorAt UpdateRegs updateWords entryEnd fullKernelCells KernelRegs integralMatrix integralRhs
  scratchLayout clearFractions fullKernel_footprint normalized_reads normalizationCells keep_packet
  update_regs_keep start_workspace scaleCells denCells scaleScratch areaEnd solve_integers
  workspace_capacity integral_matrix_det solveFee coreFee memberBudget core_paid incumbentAt
  from LinftySVP.Layered.Impl.Candidate
open private KernelRegs.mk UpdateRegs.one UpdateRegs.zero UpdateRegs.dim Workspace.mat Workspace.vector Workspace.gram
  Workspace.rhs Workspace.adj Workspace.prod Workspace.square from LinftySVP.Layered.Impl.Candidate

private theorem start_normalized (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized w a 2 (updateWords a b v)) (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (roomW : coefficientBound a b v+1 ≤ (w.env 0).width) :
    let p := entryEnd w (updateWords a b v)
    Path w (fullKernelCells p a.n) (.seq (block scratchLayout) clearFractions) m (19*(a.n*a.n+a.n)+34)
      (fun u => KernelRegs a.n p u ∧ MatrixAt u p (integralMatrix a v) ∧
        VectorAt u (p+a.n*a.n) (integralRhs a v)) := by
  let p := entryEnd w (updateWords a b v)
  have above := w.above
  have low : 257 ≤ p := by unfold p entryEnd; omega
  obtain ⟨u,k,start,hk,fu,setup⟩ := start_workspace data regs size
  have read := keep_packet data fu (by decide)
  have ru := update_regs_keep regs fu (by decide)
  obtain ⟨t,j,clear,hj,ft,mat,vec⟩ := normalize read ru setup size (mat_small a b v) (vec_small a b v) (denominator_le a v) roomW
  have first : ({42,43,44,45,46,47,48,49,50,51}:Finset ℕ) ⊆ fullKernelCells p a.n := by
    intro i hi; simp [fullKernelCells] at hi ⊢; omega
  have next : normalizationCells p a.n ⊆ fullKernelCells p a.n := by
    intro i hi; simp [normalizationCells,denCells,scaleCells,scaleScratch,fullKernelCells,areaEnd] at hi ⊢; omega
  have kept (i : ℕ) (hi : i≤51) (ne : i≠49) := ft i (by simp [normalizationCells,denCells,scaleCells,scaleScratch]; omega)
  have coeffs : KernelRegs a.n p t :=
    KernelRegs.mk ((kept 4 (by decide) (by decide)).trans (UpdateRegs.one ru)) ((kept 5 (by decide) (by decide)).trans (UpdateRegs.zero ru))
     ((kept 7 (by decide) (by decide)).trans (UpdateRegs.dim ru)) ((kept 43 (by decide) (by decide)).trans (Workspace.mat setup))
     ((kept 44 (by decide) (by decide)).trans (Workspace.vector setup)) ((kept 45 (by decide) (by decide)).trans (Workspace.gram setup))
     ((kept 46 (by decide) (by decide)).trans (Workspace.rhs setup)) ((kept 47 (by decide) (by decide)).trans (Workspace.adj setup))
     ((kept 48 (by decide) (by decide)).trans (Workspace.prod setup)) ((kept 50 (by decide) (by decide)).trans (Workspace.square setup))
  exact ⟨t,_,start.seq clear,by omega,(fu.mono first).trans (ft.mono next),coeffs,normalized_reads a v t p mat vec⟩

theorem kernel_run (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized w a 2 (updateWords a b v)) (data : PacketData w (updateWords a b v) m)
    (regs : UpdateRegs a w m) (prior : m 40=incumbentAt w a)
    (norm : coefficientBound a b v+1 ≤ (w.env 0).width)
    (word : kernelWidth a.n (coefficientBound a b v) ≤ (w.env 0).width) :
    Path w (footprint w) Candidate.IntegerPreimage.code m (memberBudget a)
      (fun u => PacketData w (updateWords a b v) u ∧ UpdateRegs a w u ∧ u 40=incumbentAt w a ∧
        u 41=if v ∈ lattice a.B then 1 else 0) := by
  let p := entryEnd w (updateWords a b v)
  have above := w.above
  have pos : w.ptr≤p := by dsimp [p,entryEnd]; omega
  have cap : areaEnd a.n p≤w.hi := workspace_capacity a size
  obtain ⟨u,k,initial,b₁,f,state,mat,vec⟩ := start_normalized a w b v m size data regs norm
  obtain ⟨cm,cv⟩ := integer_bounds a b v
  obtain ⟨t,j,finish,b₂,g,out⟩ := solve_integers (integralMatrix a v) (integralRhs a v) a.valid.1 (integral_matrix_det a v)
    (by omega : 257 ≤ p) cap state mat vec cm cv word
  have full := f.trans g
  have bank (i : ℕ) (low : i≤40) := full i (by simp [fullKernelCells]; omega)
  have packet (i : ℕ) (hi : w.ptr ≤ i) (lo : i<p) := full i (by simp [fullKernelCells]; omega)
  have old : PacketData w (updateWords a b v) t := by
    refine ⟨(bank 0 (by decide)).trans data.base,(bank 1 (by decide)).trans data.brkReg,(bank 2 (by decide)).trans data.top,
      (full 257 (by simp [fullKernelCells]; omega)).trans data.brk,data.room,(packet _ le_rfl (by dsimp [p,entryEnd]; omega)).trans data.head,?_⟩
    intro i hi; exact (packet _ (by omega) (by dsimp [p,entryEnd]; omega)).trans (data.word i hi)
  have stable : UpdateRegs a w t := update_regs_keep regs full (by
    apply Finset.disjoint_left.mpr; intro i hi reg; simp at reg; simp [fullKernelCells] at hi; omega)
  refine ⟨t,_,initial.seq finish,?_,full.mono (fullKernel_footprint pos cap),old,stable,(bank 40 (by decide)).trans prior,?_⟩
  · apply le_trans _ (core_paid a); unfold coreFee; omega
  · have law := remainders_iff a v
    by_cases yes : v ∈ lattice a.B
    · simpa only [ite_eq_left yes,ite_eq_left (law.mpr yes)] using out
    · simpa only [ite_eq_right yes,ite_eq_right (law.not.mpr yes)] using out

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
