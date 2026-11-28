import LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
import LinftySVP.Layered.Impl.ReduceBasis.KernBlock
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProductFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

/-- Instruction bound for both copies, the descriptor setup and the complete
Gram/block code, with the computed width of this particular input. -/
def blockFee {m d} (B : Mat m d) (len : ℕ) :=
  let c₁ := SlideFrameCopy.copyFee (2*(m*d))
  let c₂ := SlideFrameCopy.copyFee (2*(m*len))
  c₁+(9+(3+(3+(Kern.blockSteps m d len (SlideGramSize.gramWidth B)+(3+(c₂+0))))))

theorem blockPaid {m d} (B : Mat m d) (fp p src dst bs ss ls os start len : ℕ)
    (hf : 257<fp) (gap : fp+96≤p) (fromB : Buffer fp p src (2*(m*d))) (toB : Buffer fp p dst (2*(m*len)))
    (hb : bs<42) (hs : ss<42) (hl : ls<42) (ho : os<42) (rank : FasterSVP.GDD26.FullColRank B) :
    PaidRule (SlideMatrices.blockMatrix 0 1 bs ss ls os) (blockArea fp p m d len dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs src,field fp ss start,field fp ls len,field fp os dst,
       field fp 11 p,basis src B] [basis dst (C5.block B start len)] (blockFee B len) := by
  let target := SlideBlock.target p m d
  have dE := toB.ending
  have apart := fromB.separated
  change src+2*(m*d)≤fp ∨ fp+96≤ src at apart
  have tr : p≤target := by dsimp [target,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  obtain ⟨bi,ci⟩ := paidCopyPlane B fp 0 1 bs 11 src p hf fromB.high (by omega) (by omega)
    (by omega) (by decide) (Or.inr fromB.ending)
  obtain ⟨bo,co⟩ := paidCopyPlane (C5.block B start len) fp 0 ls 42 os target dst hf (by omega) toB.high (by omega)
    (by decide) (by omega) (Or.inl (by omega))
  let W := SlideGramSize.gramWidth B
  let b : Budget := (bi.join bo).join ⟨0,SlideBlock.limit p m d len+start+3*len+1,3*W+2+(1+m*(2*W+1))⟩
  refine ⟨b,fun w hw => ?_⟩
  obtain ⟨both,extra⟩ := Budget.fits_join.mp hw
  obtain ⟨inFit,outFit⟩ := Budget.fits_join.mp both
  obtain ⟨room,wide⟩ := extra
  change SlideBlock.limit p m d len+start+3*len+1≤w.hi at room
  change 3*W+2+(1+m*(2*W+1))≤(w.env 0).width at wide
  have one : 1≤W := by
    dsimp only [W,SlideGramSize.gramWidth]; have z := Nat.one_le_pow 2 (C5.width B+2) (by omega); omega
  exact Kern.blockFrameP w B fp p src dst bs ss ls os start len W _ _ hf gap fromB toB hb hs hl ho
    (ci w inFit) (co w outFit) ⟨one,by omega,by omega,by omega,by omega⟩
    (SlideGramSize.gramOperands B rank) (by omega) (by omega) (by omega)

theorem projectionActual {m d k qs} (l : Layout m d k qs) (B : Mat m d) (rank : FasterSVP.GDD26.FullColRank B) :
    SlideBudget.actual (projectionPath l B) ≤ blockFee B k := by
  apply (SlideBudget.paid_iff (projectionPath l B) _).mp
  exact blockPaid B l.fp l.work l.cp l.hp 19 40 5 20 0 k l.high (by short_layout l)
    ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
    ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩ (by decide) (by decide) (by decide) (by decide) rank

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
