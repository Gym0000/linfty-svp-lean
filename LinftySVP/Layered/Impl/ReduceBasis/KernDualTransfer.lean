import LinftySVP.Layered.Impl.ReduceBasis.KernDualInterface
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideTransfer (linear)
open private SlideTransfer.cell from LinftySVP.Layered.Impl.ReduceBasis.SlideTransfer
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

/-- Recover the existing fee and its frame after proving execution in the requested window. -/
theorem reprice {w t D P Q f g} (paid : Paid t D P Q f) (run : Top.PFrag w t D P Q g) :
    Top.PFrag w t D P Q f := by
  apply Kern2.paidP paid
  intro u hu
  obtain ⟨v,k,st,_⟩ := run u hu
  exact ⟨v,k,st⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
theorem basicSlotsP (w : Window) (fp ms ds ps m d p : ℕ) (hf : 257 < fp)
    (sm : fp+ms < w.hi) (sd : fp+ds < w.hi) (sp : fp+ps < w.hi)
    (mh : m < w.hi) (dh : d < w.hi) (ph : p < w.hi) :
    Top.PRule w (SlideWorkspace.basic ms ds ps) {155,160,161,164} (params fp ms ds ps m d p)
      [reg 160 m,reg 161 d,reg 164 p] 9 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+0))) ?_ (by decide)
  adv (Top.loadP w fp ms m 160 hf sm mh)
  adv (Top.loadP w fp ds d 161 hf sd dh)
  adv (Top.loadP w fp ps p 164 hf sp ph)
  exact Top.finishP (by glue_reads)

set_option maxHeartbeats 1400000 in
private theorem pairCellP (w : Window) {m d} (A : Mat m d) (src dst : ℕ) (i : Fin m) (j : Fin d)
    (mh : m < w.hi) (dh : d < w.hi) (se : src+2*(m*d) ≤ w.hi) (de : dst+2*(m*d) ≤ w.hi)
    (wide : Rational.Width (A i j) (w.env 0).width) :
    Top.PFrag w (SlideMatrices.transferCell false) (SlidePlane.writes (dst+2*linear j i))
      (fun u => SlideTransfer.Input A false src dst u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ))
      (fun v => Rational.Pair v (dst+2*linear j i) (A i j)) 15 := by
  apply Kern2.paidP (SlideStraightCost.paid (SlideTransfer.cell A false src dst i j) (SlideTransfer.cell_price false))
  intro u h
  have hs := h.1.srcHigh
  have hd := h.1.destHigh
  have ix := Gram.index_lt i j
  have jx : linear j i < m*d := by simpa only [linear,Nat.mul_comm] using Gram.index_lt j i
  have num : u (src+2*linear i j)=(A i j).num := h.1.num i j
  have den : u (src+2*linear i j+1)=((A i j).den : ℤ) := h.1.den i j
  have ne (b : ℕ) (hb : b ≤ 149) : src+2*linear i j≠b := by omega
  have ne' (b : ℕ) (hb : b ≤ 149) : src+2*linear i j+1≠b := by omega
  have dw (b : ℕ) (hb : b ≤ 149) : b≠dst+2*linear j i := by omega
  have source : ((src : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))).toNat=src+2*linear i j := by dsimp [linear]; omega
  have next : ((src : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))+1).toNat=src+2*linear i j+1 := by dsimp [linear]; omega
  have target : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))).toNat=dst+2*linear j i := by dsimp [linear]; omega
  have last : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))+1).toNat=dst+2*linear j i+1 := by dsimp [linear]; omega
  have wn := wide.num
  have wd := wide.den
  refine ⟨_,_,Steps.block _ ?_⟩
  simp (disch := omega) [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,h.1.rows,h.1.rank,h.1.source,h.1.dest,
    h.2.1,h.2.2,source,next,target,last,num,den,ne,ne',dw]
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | omega | exact Top.abBelow (by dsimp only [linear] at *; omega)

private theorem pairTableP (w : Window) {d} (A : Mat d d) (src dst : ℕ) (hs : 257<src) (hd : 257<dst)
    (sep : src+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ src) (dh : d < w.hi)
    (se : src+2*(d*d) ≤ w.hi) (de : dst+2*(d*d) ≤ w.hi) (wide : ∀ i j, Rational.Width (A i j) (w.env 0).width) :
    Top.PRule w (SlideMatrices.transferCode false) (SlideFrameCopy.external dst (2*(d*d)))
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,basis src A] [basis dst A.transpose] (SlideTransfer.tableFee false d d) := by
  have table := Kern.paintP w (SlideTransfer.colMap dst d d hd) A (SlideTransfer.Input A false src dst)
    (SlideMatrices.transferCell false) 15 (fun fr h => h.keep fr) (fun _ h => ⟨h.rows,h.rank⟩) (by omega) dh dh
    (fun i j => pairCellP w A src dst i j dh dh se de (wide i j))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds,basis_holds] at h
  obtain ⟨r,c,ps,pd,data⟩ := h
  have payload := SlideTransfer.pairData A src u (SlideWire.toPairs _ _ _ data)
  obtain ⟨v,k,st,bd,fr,out⟩ := table u ⟨r,c,ps,pd,hs,hd,sep,payload.1,payload.2⟩
  refine ⟨v,k,st,?_,fr.mono ?_,SlideWire.fromPairs _ _ _ (fun i j => out.2 j i),trivial⟩
  · unfold SlideTransfer.tableFee SlideTransfer.cellFee; simp only [Bool.false_eq_true,ite_false]
    exact bd.trans (by ring_nf; omega)
  · intro i hi
    simp [SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
      Port.reg,SlideFrameCopy.external,show ctl=256 from rfl] at *
    omega

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· intro i hi; simp [SlideFrameCopy.external] at *; omega)))
/-- Two-word transposition in either disjoint placement, for both copies in returnDual. -/
theorem transferSquareP (w : Window) {d} (A : Mat d d) (fp src dst ds ss os : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (sep : src+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ src)
    (sd : fp+ds < w.hi) (sp : fp+ss < w.hi) (so : fp+os < w.hi) (dh : d < w.hi)
    (sh : src < w.hi) (oh : dst < w.hi) (se : src+2*(d*d) ≤ w.hi) (de : dst+2*(d*d) ≤ w.hi)
    (wide : ∀ i j, Rational.Width (A i j) (w.env 0).width) :
    Top.PRule w (SlideMatrices.transfer false ds ds ss os) (SlideFrameCopy.external dst (2*(d*d)))
      [reg 3 fp,field fp ds d,field fp ss src,field fp os dst,basis src A] [basis dst A.transpose]
      (SlideTransfer.frameFee false d d) := by
  apply reprice (paidTransferSquare A fp src dst ds ss os hf hs hd sep)
  apply Top.beginP
  adv₂ (basicSlotsP w fp ds ds ss d d src hf sd sd sp dh dh sh)
  adv₂ (Top.loadP w fp os dst 166 hf so oh)
  apply Top.advanceP (pairTableP w A src dst hs hd sep dh se de wide)
  · dual_frame_reads
  · exact fun _ hi => hi
  exact Top.finishP (by glue_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
