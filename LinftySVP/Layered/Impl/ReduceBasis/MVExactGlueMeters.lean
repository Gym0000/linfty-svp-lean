import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFinishBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoeffMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps Mapped
set_option maxRecDepth 12000

theorem glueTailMeters (w : Window) {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n limit sp : ℕ)
    (bd : GlueTailBounds w B s fp up limit) (within : sp<limit) :
    WindowRun w (seqs [joinCost,measure]) (fun u => Selection B s fp up desc n u ∧ u 146=(sp:ℤ))
      (fun v => Charged B s fp up desc n v ∧ v 146=(sp:ℤ)) := by
  have hu := bd.high
  have sep := bd.sep
  have packet := bd.packet
  change fp+2+3*d<w.hi at packet
  apply gluePost (UniformMappedMeters.fragment B s fp up desc n sp (by omega) hu)
  intro u pre
  let C := applyChange B s.out
  let t := svpPrepared C
  let base := width B+width C
  let total := base+width (SlideWire.changeGrid s.out)
  let arg := total+zwidth t.out
  have wide := bd.operands
  have eq : arg=Mapped.widthArg B s.out := by simp only [arg,total,base,C,t,Mapped.widthArg,Mapped.change_width]
  rw [←eq] at wide
  have count := bd.work
  have pk := bd.peak
  have income := congrArg Run.localOps (Mapped.fields B s)
  have peaks := congrArg Run.peak (Mapped.fields B s)
  change (mappedSVP B s).localOps=s.localOps+t.localOps+arithmeticFee (Mapped.widthArg B s.out) at income
  change (mappedSVP B s).peak=max (max s.peak t.peak) (Mapped.widthArg B s.out) at peaks
  rw [←eq] at income peaks
  have loc : (mappedSVP B s).localOps ≤ (mappedSVP B s).work := Nat.le_add_right ..
  have small (z : ℕ) (hz : z ≤ (w.env 0).width) : addressBits z ≤ (w.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have bU := small (width (SlideWire.changeGrid s.out)) (by omega)
  have entries := C5.Widths.entry_of_width (SlideWire.changeGrid s.out) (show width (SlideWire.changeGrid s.out) ≤ (w.env 0).width by omega)
  have capVec : UniformPrepared.coeffWords t.out ≤ (w.env 0).width := by
    unfold UniformPrepared.coeffWords
    refine max_le (by omega) (max_le (by omega) (max_le (small _ (by omega)) ?_))
    let k := d*(zwidth t.out+1)
    have inc : (1+k).size ≤ k.size+1 := Nat.size_le.mpr (by
      rw [pow_succ]; have := Nat.lt_size_self k; omega)
    have := Preprocessing.Encoding.natSize_mul_le d (zwidth t.out+1)
    have w1 : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
    have w2 : (zwidth t.out+1).size ≤ zwidth t.out+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [k] at inc
    omega
  have vector := UniformPrepared.coeffWidthIn 146 139 sp w.hi (w.env 0).width t.out
    (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by have := bd.winner; omega))
    (Kern.window_bits w) capVec
  let h := pre.1
  obtain ⟨sp',ptr,vec⟩ := h.selected
  have eq : sp'=sp := by have := pre.2; omega
  subst sp'
  obtain ⟨a,j,join,fa,sum⟩ := glueJoin w s.localOps s.peak t.localOps t.peak (by omega) (count _ (by omega)) (count _ (by omega)) (count _ (by omega)) (count _ (by omega)) u ⟨h.saved.oldOps,h.saved.oldPeak,h.cash,h.lit.1⟩
  have sa := h.saved.keep fa (by
    intro i hit touched
    simp [keptCells,keptRegs] at hit
    simp [joinWrites,show ctl=256 from rfl] at touched
    omega)
  obtain ⟨b,c,prep,fb,mat,bval⟩ := glueChange w B s fp up desc n hu (by omega) (by omega) bd.dimension (by omega)
    (small (width B) (by omega)) (small (width C) (by omega)) a
    ⟨sa,(fa 161 (by decide)).trans h.dim,(fa 152 (by decide)).trans h.widthC,(fa 44 (by decide)).trans h.lit.1⟩
  have lb := local_literals ((fa.mono (by decide)).trans (fb.mono (by decide)) : SameOutside (locals 256) u b) h.lit
  have matrix := Top.fillMatrixMeterP w (SlideWire.changeGrid s.out) up hu (by omega) bd.dimension bd.dimension
    bU (fun i j => ⟨(entries i j).num,(entries i j).den⟩)
  obtain ⟨v,k,wU,_,fc,result⟩ := matrix b (by
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds,SlideMemory.basis_holds]
    refine ⟨lb.1,lb.2.1,lb.2.2,mat.height,mat.columns,mat.first,mat.pitch,?_⟩
    apply SlideWire.fromPairs
    intro i j
    simpa only [show up+i.val*(2*d)+2*j.val=up+2*(i.val*d+j.val) by ring] using mat.cell i j)
  obtain ⟨e,l,acc,ab,fd,subtotal,_⟩ := InstallWindow.addWordsP w 252 252 152 base (width (SlideWire.changeGrid s.out)) (by omega)
    (Kern.bits_nat (small base (by dsimp only [base]; omega))) (Kern.bits_nat bU) v
    ⟨(SlideMemory.scalar_holds ..).mpr ((fc 252 (by decide)).trans bval),result.1,trivial⟩
  let E := joinWrites ∪ changeWrites ∪ MV.widthWrites ∪ {252}
  have ue : SameOutside E u e := (fa.mono (by decide)).trans
    ((fb.mono (by decide)).trans ((fc.mono (by decide)).trans (fd.mono (by decide))))
  obtain ⟨f,q,zw,qb,fe,sizeZ⟩ := vector w ⟨le_rfl,le_rfl⟩ e
    ⟨local_literals (ue.mono (by decide : E⊆locals 256)) h.lit,(ue _ (by decide)).trans h.dim,(ue _ (by decide)).trans ptr,
      vec.keep (by decide : 256≤257) (ue.mono (by decide))⟩
  obtain ⟨g,r,addArg,rb,fg,amount,_⟩ := InstallWindow.addWordsP w 154 252 139 total (zwidth t.out) (by omega)
    (Kern.bits_nat (small total (by omega))) (Kern.bits_nat (small (zwidth t.out) (by omega))) f
    ⟨(SlideMemory.scalar_holds ..).mpr ((fe 252 (by decide)).trans ((SlideMemory.scalar_holds ..).mp subtotal)),
      (SlideMemory.scalar_holds ..).mpr sizeZ,trivial⟩
  have ug : SameOutside costRegs u g :=
    ((ue.mono (by decide : E⊆costRegs)).trans (fe.mono (by decide))).trans (fg.mono (by decide))
  let J := changeWrites ∪ MV.widthWrites ∪ {252} ∪ UniformCoeff.area ∪ {154}
  have ag : SameOutside J a g := (fb.mono (by decide)).trans ((fc.mono (by decide)).trans
    ((fd.mono (by decide)).trans ((fe.mono (by decide)).trans (fg.mono (by decide)))))
  have lg := local_literals (ug.mono (by decide : costRegs⊆locals 256)) h.lit
  have cash := sum.keep ag (by decide) (by decide)
  obtain ⟨out,jj,pay,pb,_,_⟩ := ShortPage.chargeP w arg (s.localOps+t.localOps) (max s.peak t.peak) (by omega)
    (count _ (by omega)) (small _ (by omega)) (count _ (by omega)) (count _ (by omega)) g (by
    simp only [SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,
      SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds]
    exact ⟨lg.1,lg.2.1,lg.2.2,(SlideMemory.scalar_holds ..).mp amount,cash.1,cash.2⟩)
  have path := join.seq ((prep.seq (wU.seq (acc.seq (zw.seq (addArg.seq (pay.seq (Steps.skip w out))))))).seq (Steps.skip w out))
  exact ⟨out,_,path⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
