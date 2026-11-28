import LinftySVP.Layered.Impl.ReduceBasis.UniformMappedJoin
import LinftySVP.Layered.Impl.ReduceBasis.UniformCoeff
import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixMeter
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedMeters
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open Mapped
set_option maxRecDepth 12000

def ChangeInput {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n : ℕ) (u : Memory) : Prop :=
  Saved B s fp up desc n u ∧ u 161=(d : ℤ) ∧ u 152=(width (applyChange B s.out) : ℤ) ∧ u 44=0

theorem changeFragment {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n : ℕ)
    (hf : 257<fp) (hu : 257<up) :
    Fragment (block changeOps) changeWrites (ChangeInput B s fp up desc n)
      (fun v => BasisAt (SlideWire.changeGrid s.out) up (2*d) v ∧
        v 252=((width B+width (applyChange B s.out) : ℕ) : ℤ)) := by
  apply UniformSupport.block changeOps (by simp [changeOps,Named.Op.lower])
  · intro u v h g
    have ne (r : ℕ) (hr : r≤255) : fp+1≠r := by omega
    simp (disch := decide) [changeOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.1.origin,g.1.origin,h.1.widthB,g.1.widthB,
      h.1.changePtr,g.1.changePtr,h.2.1,g.2.1,h.2.2.1,g.2.2.1,h.2.2.2,g.2.2.2,(by omega),ne]
  · intro u h
    exact ⟨_,change_path B s hu hf h.1 h.2.1 h.2.2.1 h.2.2.2⟩

theorem matrixFragment {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) :
    Fragment basisWidth widthWrites (fun u => BasisAt A p (2*d) u ∧ Literals u)
      (fun v => v 152=(width A : ℤ)) := by
  have raw := (SlideMemory.matrixMeter A p hp).weaken
    (P' := fun u => BasisAt A p (2*d) u ∧ Literals u) (by
      intro u h
      simp only [SlideMemory.matrixArgs,SlideMemory.literals,List.cons_append,List.nil_append,
        SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds,
        SlideMemory.basis_holds]
      refine ⟨h.2.1,h.2.2.1,h.2.2.2,h.1.height,h.1.columns,h.1.first,h.1.pitch,?_⟩
      apply SlideWire.fromPairs
      intro i j
      simpa only [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] using h.1.cell i j)
    (fun _ h => (SlideMemory.scalar_holds ..).mp h.1)
  apply SlideMemory.sameResult raw
  intro u h
  exact basisWidth_path A p (2*d) u h.1 h.2

/-- The pointer is a logical parameter here. `UniformMappedTail.fragment`
later takes a finite maximum over all allowed pointer choices. -/
theorem fragment {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n sp : ℕ)
    (hf : 257<fp) (hu : 257<up) :
    Fragment (seqs [joinCost,measure]) costRegs
      (fun u => Selection B s fp up desc n u ∧ u 146=(sp : ℤ))
      (fun v => Charged B s fp up desc n v ∧ v 146=(sp : ℤ)) := by
  let C := applyChange B s.out
  let t := svpPrepared C
  let base := width B+width C
  let total := base+width (SlideWire.changeGrid s.out)
  let arg := total+zwidth t.out
  obtain ⟨bj,rj⟩ := UniformMappedJoin.fragment s.localOps s.peak t.localOps t.peak
  obtain ⟨bc,rc⟩ := changeFragment B s fp up desc n hf hu
  obtain ⟨bm,rm⟩ := matrixFragment (SlideWire.changeGrid s.out) up hu
  obtain ⟨ba,ra⟩ := SlideMemory.addReg 252 252 152 base (width (SlideWire.changeGrid s.out))
  obtain ⟨bz,rz⟩ := UniformCoeff.fragment sp t.out
  obtain ⟨bg,rg⟩ := SlideMemory.addReg 154 252 139 total (zwidth t.out)
  obtain ⟨bp,rp⟩ := SlideMemory.chargeMeter arg (s.localOps+t.localOps) (max s.peak t.peak)
  refine ⟨bj.join (bc.join (bm.join (ba.join (bz.join (bg.join bp))))),fun w fit u pre => ?_⟩
  simp only [Budget.fits_join] at fit
  obtain ⟨jf,cf,mf,af,zf,gf,pf⟩ := fit
  let h := pre.1
  obtain ⟨sp',ptr,vec⟩ := h.selected
  have eq : sp'=sp := by have := pre.2; omega
  subst sp'
  have save {v w D} (fr : SameOutside D v w) (sub : D⊆costRegs) (old : Saved B s fp up desc n v) :
      Saved B s fp up desc n w := old.keep fr (by
    intro i hit bad; have ix := sub bad
    simp [keptCells,keptRegs] at hit
    have cr : costRegs ⊆ (Finset.Ico 10 253 \ {249,250,251}) ∪ {ctl} := by decide
    have it := cr ix
    simp [show ctl=256 from rfl] at it; omega)
  obtain ⟨a,j,join,jb,fa,sum⟩ := rj w jf u ⟨h.saved.oldOps,h.saved.oldPeak,h.cash,h.lit.1⟩
  have sa := save fa Finset.subset_union_left h.saved
  have da := (fa 161 (by decide)).trans h.dim
  have la := local_literals (fa.mono (by decide : joinWrites⊆locals 256)) h.lit
  obtain ⟨b,c,prep,cb,fb,mat,bval⟩ := rc w cf a ⟨sa,da,(fa 152 (by decide)).trans h.widthC,la.1⟩
  have lb : Literals b := ⟨(fb _ (by decide)).trans la.1,(fb _ (by decide)).trans la.2.1,(fb _ (by decide)).trans la.2.2⟩
  obtain ⟨v,k,wU,kb,fc,cw⟩ := rm w mf b ⟨mat,lb⟩
  obtain ⟨e,l,acc,ab,fd,subtotal,_⟩ := ra w af v
    ⟨(SlideMemory.scalar_holds ..).mpr ((fc 252 (by decide)).trans bval),(SlideMemory.scalar_holds ..).mpr cw,trivial⟩
  let E := joinWrites ∪ changeWrites ∪ widthWrites ∪ {252}
  have ue : SameOutside E u e := (((fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)).mono
    Finset.subset_union_left |>.trans (fc.mono Finset.subset_union_right)).mono Finset.subset_union_left |>.trans (fd.mono Finset.subset_union_right)
  have litE : Literals e := ⟨(ue _ (by decide)).trans h.lit.1,(ue _ (by decide)).trans h.lit.2.1,(ue _ (by decide)).trans h.lit.2.2⟩
  obtain ⟨f,q,zw,qb,fe,sizeZ⟩ := rz w zf e
    ⟨litE,(ue _ (by decide)).trans h.dim,(ue _ (by decide)).trans ptr,
      vec.keep (by decide : 256≤257) (ue.mono (by decide))⟩
  obtain ⟨g,r,addArg,rb,fg,amount,_⟩ := rg w gf f
    ⟨(SlideMemory.scalar_holds ..).mpr ((fe 252 (by decide)).trans ((SlideMemory.scalar_holds ..).mp subtotal)),
      (SlideMemory.scalar_holds ..).mpr sizeZ,trivial⟩
  have ug : SameOutside costRegs u g :=
    ((ue.mono (by decide : E⊆costRegs)).trans (fe.mono (by decide))).trans (fg.mono (by decide))
  let J := changeWrites ∪ widthWrites ∪ {252} ∪ UniformCoeff.area ∪ {154}
  have ag : SameOutside J a g := (fb.mono (by decide : changeWrites⊆J)).trans
    ((fc.mono (by decide : widthWrites⊆J)).trans ((fd.mono (by decide : {(252 : ℕ)}⊆J)).trans
      ((fe.mono (by decide : UniformCoeff.area⊆J)).trans (fg.mono (by decide)))))
  have lg : Literals g := ⟨(ug _ (by decide)).trans h.lit.1,(ug _ (by decide)).trans h.lit.2.1,(ug _ (by decide)).trans h.lit.2.2⟩
  have cash := sum.keep ag (by decide) (by decide)
  obtain ⟨out,jj,pay,pb,_,_⟩ := rp w pf g (by
    simp only [SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,
      SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds]
    exact ⟨lg.1,lg.2.1,lg.2.2,(SlideMemory.scalar_holds ..).mp amount,cash.1,cash.2⟩)
  have path := join.seq ((prep.seq (wU.seq (acc.seq (zw.seq (addArg.seq (pay.seq (Steps.skip w out))))))).seq (Steps.skip w out))
  obtain ⟨out',phys,fr,result⟩ := costs_path B s hf hu h
  have equal : out=out' := phys.memory path
  subst out'
  exact ⟨out,_,path,by change j+(c+(k+(l+(q+(r+(jj+0))))))+0 ≤ _; change _ ≤ bj.steps+(bc.steps+(bm.steps+(ba.steps+(bz.steps+(bg.steps+bp.steps))))); omega,
    fr,result,(fr 146 (by decide)).trans ptr⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedMeters
