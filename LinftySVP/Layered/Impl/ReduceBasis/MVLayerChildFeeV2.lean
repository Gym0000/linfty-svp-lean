import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChild
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerThresholdDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBodyFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisWidthCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkPointCostV2

/-! The child phase of one layer (`childParts`: target point, rank switch,
child dimensions, the lower VEnum, hand-back and outer selection) at its
actual count, along the same run as `child_path`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def childFee {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i : ℕ) :=
  (8+(91+60*controlWidth B)*m)+3+
    ((29+5*m.size+5*r.size+(10+(34+5*C5.width (C5.initCols B))*r)*m)+pointTime m (pwidth (targetValue B i)))+
    ((C5.cvp (C5.initCols B) V (targetValue B i)).work+
      (C5.enumerateLoop (C5.initCols B) V (targetValue B i) (2^r)
        (Enum.seedTable (C5.cvp (C5.initCols B) V (targetValue B i)).out)).work+Enum.extraFee r)+3+4

theorem child_count {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i : ℕ) (iv : a index.val=(i : ℤ))
    (ops pk : ℕ) (cash : Ledger a ops pk) (rk : FasterSVP.GDD26.FullColRank B) (limit : i≤layerFuel B)
    (facets : Facets (C5.initCols B) V) :
    Executed.count (seqs childParts) a ≤ childFee B V i := by
  let cp := scratch tb m (r+1) n
  let pt := pointAt tb (r+1) n
  let t := targetValue B i
  let H := childHeap tb m r n
  let D := childRegs∪H
  have p0 : tb≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have p1 : pt+2*m=cp := rfl
  have hi := h.base.data.tableHigh
  have reg {Q : Finset ℕ} (low : Q⊆childRegs) : Q⊆D := low.trans Finset.subset_union_left
  obtain ⟨b,calcT,ab,pointB⟩ := target_path h i iv
  have targetC := target_count h rk i limit iv
  have hb := h.keep ab (by decide) (fun _ w => p0.trans (Finset.mem_Ico.mp w).1) (by decide)
  let os : Ops := [dec rank,mov target point,mov arena childArena]
  let c := evalBlock os b
  have changeRank := Physical.blockRun os b (by simp [os,dec,mov,Named.Op.lower])
  have bc := evalBlock_frame (ops := os) (m := b) (d := ({161,165,168} : Finset ℕ)) (by
    simp [os,dec,mov,rank,target,arena,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have rk' : b 161=((r+1 : ℕ) : ℤ) := hb.base.mat.columns
  have tpB : b 212=(pt : ℤ) := hb.targetPtr
  have cpB : b 211=(cp : ℤ) := hb.child
  have desc : c rank.val=(r : ℤ) ∧ c target.val=(pt : ℤ) ∧ c arena.val=(cp : ℤ) := by
    simp [c,os,dec,mov,rank,target,arena,point,childArena,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,rk',tpB,cpB,hb.base.literals.1,hb.base.literals.2.1]
  have cd := hb.base.data.keep (bc.mono Finset.subset_union_left) (by decide) (H := ∅) (by simp)
  have mat : BasisAt (C5.initCols B) p s c := ⟨(bc _ (by decide)).trans hb.base.mat.height,desc.1,
    (bc _ (by decide)).trans hb.base.mat.first,(bc _ (by decide)).trans hb.base.mat.pitch,cd.matrixHigh,fun i j => cd.matrix i j.castSucc⟩
  have old : Face.Raw (C5.initCols B) t V p s pt vp c := ⟨mat,pointB.keep (by decide : 256≤257) (bc.mono (by decide)),
    desc.2.1,(bc _ (by decide)).trans hb.base.facets,(bc _ (by decide)).trans hb.base.count,cd.facetHigh,cd.list⟩
  have litC := local_literals (bc.mono (by decide : ({161,165,168} : Finset ℕ)⊆locals 169)) hb.base.literals
  obtain ⟨e,price,ce,input⟩ := Face.dimensions_path _ t V old litC
  -- the two halves of `dimensions`
  obtain ⟨c₁,first,fr₁,_⟩ := basisWidth_path (C5.initCols B) p s c old.matrix litC
  have widthC := basisWidth_count (C5.initCols B) p s c old.matrix litC
  have ra := old.keep fr₁ (by decide : widthWrites⊆Face.bankArea) (by decide)
  have la := local_literals (fr₁.mono (show widthWrites⊆locals 153 by decide)) litC
  obtain ⟨e₁,next,_,_⟩ := pointWidth_path t target wt pt c₁ (by decide) (by decide) (by decide)
    (by decide) la ra.matrix.height ra.pointPtr ra.point
  have pointC := pointWidth_count t target wt pt c₁ (by decide) (by decide) (by decide)
    (by decide) la ra.matrix.height ra.pointPtr ra.point
  have dimEq : Executed.count dimensions c=Executed.count basisWidth c+Executed.count (pointWidth target wt) c₁ := by
    change Executed.count (.seq basisWidth (pointWidth target wt)) c=_
    rw [Executed.seq first next]
  have lay : Walk.Arrangement (C5.initCols B) V p s pt vp cp (cp+r) :=
    ⟨by omega,fun i j => (cd.before i j.castSucc).trans_le (by omega),p1.le,cd.facetEnd.trans (by omega),le_rfl⟩
  have reg0 (q : MV.R) (free : q.val∉targetRegs) := ab q.val (by have := q.isLt; simp [words,free]; omega)
  have cashB := Ledger.mk ((reg0 ledger (by decide)).trans cash.1) ((reg0 peak (by decide)).trans cash.2)
  have cashE := (cashB.keep bc (by decide) (by decide)).keep ce (by decide) (by decide)
  obtain ⟨f,child,_⟩ := Enum.body_path input lay ((ce _ (by decide)).trans desc.2.2) ops pk cashE
  have enumC := Enum.body_count input lay ((ce _ (by decide)).trans desc.2.2) ops pk cashE (init_fullRank rk) facets
  let back : Ops := [mov list Enum.output,mov number Enum.length,inc rank]
  let g := evalBlock back f
  have save := Physical.blockRun back f (by simp [back,mov,inc,Named.Op.lower])
  let select : Ops := [mov table parentTable,mov slots capacity,mov wb outerWidth,.const target 0]
  have restore := Physical.blockRun select g (by simp [select,mov,Named.Op.lower])
  have t5 := restore.seq (Physical.skip _)
  have t4 := save.seq t5
  have t3 := child.seq t4
  have t2 := price.seq t3
  have t1 := changeRank.seq t2
  change Executed.count (.seq targetPoint (.seq (block os) (.seq dimensions (.seq Enum.body (.seq (block back)
    (.seq (block select) .skip)))))) a ≤ _
  rw [Executed.seq calcT t1,Executed.seq changeRank t2,Executed.seq price t3,Executed.seq child t4,Executed.seq save t5,
    Executed.seq restore (Physical.skip _),Executed.skip,Executed.block os b (by simp [os,dec,mov,Named.Op.lower]),
    Executed.block back f (by simp [back,mov,inc,Named.Op.lower]),Executed.block select g (by simp [select,mov,Named.Op.lower]),dimEq]
  change Executed.count (pointWidth target wt) c₁ ≤ pointTime m (pwidth (targetValue B i)) at pointC
  change Executed.count Enum.body e ≤ (C5.cvp (C5.initCols B) V (targetValue B i)).work+
    (C5.enumerateLoop (C5.initCols B) V (targetValue B i) (2^r)
      (Enum.seedTable (C5.cvp (C5.initCols B) V (targetValue B i)).out)).work+Enum.extraFee r at enumC
  have l₁ : os.length=3 := rfl
  have l₂ : back.length=3 := rfl
  have l₃ : select.length=4 := rfl
  unfold childFee
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
