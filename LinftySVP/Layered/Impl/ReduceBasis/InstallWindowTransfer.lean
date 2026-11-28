import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowPrefix
import LinftySVP.Layered.Impl.ReduceBasis.KernCopy

/-! The compact integer completion is physically expanded and transposed
into rational pairs in the same public window. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field)
open SlideTransfer (Input FrameInput linear)
open private SlideTransfer.cell from LinftySVP.Layered.Impl.ReduceBasis.SlideTransfer
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

theorem paidOfSafety {w t D P Q fee} (spec : Paid t D P Q fee) (safe : Safety w t P) :
    Top.PFrag w t D P Q fee := by
  obtain ⟨b,reference⟩ := spec
  intro u hu
  obtain ⟨v,k,st⟩ := safe u hu
  obtain ⟨z,j,other,paid,frame,out⟩ := reference b.window b.fits_window u hu
  have eq := uniqueMemory st other
  exact ⟨v,k,st,(SlideFuel.count_unique st other).le.trans paid,eq.symm ▸ frame,eq.symm ▸ out⟩

set_option maxHeartbeats 1400000 in
theorem compactCell (w : Window) {m d} (A : Mat m d) (src dst : ℕ) (i : Fin m) (j : Fin d)
    (mHi : m < w.hi) (dHi : d < w.hi) (sourceEnd : src+m*d ≤ w.hi) (destEnd : dst+2*(m*d) ≤ w.hi)
    (wide : bits (A i j).num ≤ (w.env 0).width) :
    Top.PFrag w (SlideMatrices.transferCell true) (SlidePlane.writes (dst+2*linear j i))
      (fun u => SlideTransfer.Input A true src dst u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ))
      (fun v => Rational.Pair v (dst+2*linear j i) (A i j)) 13 := by
  apply paidOfSafety (SlideStraightCost.paid (SlideTransfer.cell A true src dst i j) (SlideTransfer.cell_price true))
  intro u h
  have hs := h.1.srcHigh
  have hd := h.1.destHigh
  have ix := Gram.index_lt i j
  have jx : linear j i < m*d := by simpa only [linear,Nat.mul_comm] using Gram.index_lt j i
  have ne (b : ℕ) (hb : b ≤ 149) : src+linear i j≠b := by omega
  have dw (b : ℕ) (hb : b ≤ 149) : b≠dst+2*linear j i := by omega
  have source : ((src : ℤ)+((i.val : ℤ)*d+j.val)).toNat=src+linear i j := by dsimp [linear]; omega
  have target : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))).toNat=dst+2*linear j i := by
    dsimp [linear]; omega
  have targetNext : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))+1).toNat=dst+2*linear j i+1 := by
    dsimp [linear]; omega
  refine ⟨_,_,Steps.block _ ?_⟩
  simp (disch := omega) [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,h.1.rows,h.1.rank,h.1.source,h.1.dest,
    h.2.1,h.2.2,source,target,targetNext,(by simpa [SlideTransfer.pitch] using h.1.num i j),ne,dw]
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | omega
      | exact Top.abBelow (by dsimp only [linear] at *; omega)

theorem compactTable (w : Window) {m d} (A : Mat m d) (src dst : ℕ) (hd : 257 < dst)
    (mHi : m < w.hi) (dHi : d < w.hi) (sourceEnd : src+m*d ≤ w.hi) (destEnd : dst+2*(m*d) ≤ w.hi)
    (wide : ∀ i j, bits (A i j).num ≤ (w.env 0).width) :
    Runs w (SlideMatrices.transferCode true) (SlideTransfer.Input A true src dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear j i) (A i j)) := by
  have table := Kern.paintP w (SlideTransfer.colMap dst m d hd) A (SlideTransfer.Input A true src dst)
    (SlideMatrices.transferCell true) 13 (fun fr h => h.keep fr) (fun _ h => ⟨h.rows,h.rank⟩)
    (by omega) mHi dHi (fun i j => compactCell w A src dst i j mHi dHi sourceEnd destEnd (wide i j))
  exact (ofPFrag table).weaken (fun _ => id) (fun _ h => h.2)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
theorem transferLoadsP (w : Window) (fp d src dst : ℕ) (hp : 257 < fp) (frame : fp+96 < w.hi)
    (dHi : d < w.hi) (srcHi : src < w.hi) (dstHi : dst < w.hi) :
    Top.PRule w (seqs (SlideTransfer.setup 1 1 19 20)) {155,160,161,164,166}
      [reg 3 fp,field fp 1 d,field fp 19 src,field fp 20 dst]
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst] 12 := by
  have basic : Top.PRule w (SlideWorkspace.basic 1 1 19) {155,160,161,164}
      [reg 3 fp,field fp 1 d,field fp 19 src] [reg 160 d,reg 161 d,reg 164 src] 9 := by
    apply Top.beginP
    refine Top.PFrag.fee (f := 3+(3+(3+0))) ?_ (by omega)
    adv (Top.loadP w fp 1 d 160 hp (by omega) dHi)
    adv (Top.loadP w fp 1 d 161 hp (by omega) dHi)
    adv (Top.loadP w fp 19 src 164 hp (by omega) srcHi)
    exact Top.finishP (by glue_reads)
  apply Top.beginP
  refine Top.PFrag.fee (f := 9+(3+0)) ?_ (by omega)
  adv basic
  adv (Top.loadP w fp 20 dst 166 hp (by omega) dstHi)
  exact Top.finishP (by glue_reads)

theorem compactFrame (w : Window) {d} (U : Change d) (fp src dst : ℕ) (hp : 257 < fp)
    (frame : fp+96 < w.hi) (hs : 257 < src) (hd : 257 < dst) (sep : src+d*d ≤ dst)
    (dHi : d < w.hi) (srcHi : src < w.hi) (dstHi : dst < w.hi)
    (destEnd : dst+2*(d*d) ≤ w.hi) (wide : ∀ i j, bits (U i j) ≤ (w.env 0).width) :
    Runs w (SlideMatrices.transfer true 1 1 19 20)
      (FrameInput (FasterSVP.GDD26.intMatrixRat U) true fp 1 1 19 20 src dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear j i) ((U i j : ℤ) : ℚ)) := by
  let A := FasterSVP.GDD26.intMatrixRat U
  have setup : Runs w (seqs (SlideTransfer.setup 1 1 19 20))
      (FrameInput A true fp 1 1 19 20 src dst) (SlideTransfer.Input A true src dst) := by
    intro u h
    have known : Known [reg 3 fp,field fp 1 d,field fp 19 src,field fp 20 dst] u := by
      simpa only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        using And.intro h.1.1 (And.intro h.1.2.1 (And.intro h.1.2.2.2 h.2.1))
    obtain ⟨v,k,st,_,fr,out⟩ := transferLoadsP w fp d src dst hp frame dHi srcHi dstHi u known
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at out
    refine ⟨v,k,st,out.1,out.2.1,out.2.2.1,out.2.2.2,hs,hd,Or.inl (by simpa [SlideTransfer.pitch] using sep),?_,h.2.2.2⟩
    intro i j
    exact (fr _ (by simp [SlideTransfer.pitch]; omega)).trans (h.2.2.1 i j)
  have table := compactTable w A src dst hd dHi dHi (by omega) destEnd (by
    intro i j; simpa [A,FasterSVP.GDD26.intMatrixRat] using wide i j)
  exact Runs.before (SlideTransfer.setup 1 1 19 20) _ setup (table.seq (skip w _))

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
