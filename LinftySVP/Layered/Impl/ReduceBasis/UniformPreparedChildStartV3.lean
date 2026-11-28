import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPointMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerTargetV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankStride

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open MV.Layer (targetValue pointAt joinedAt point childArena index)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem childMetersIn {m r p s tp vp T X : ℕ} (C : Mat m r) (t : Point m) (V : List (Coeff r))
    (hi : 257<tp) (cap : 257≤T) (rows : m≤T) (pitch : s≤T) (pt : tp+2*m≤T)
    (cells : ∀ (i : Fin m) (j : Fin r), p+i.val*s+2*j.val+2≤T)
    (aw : T.size≤X) (mw : basisMeterWords C≤X) (pw : pointMeterWords t≤X) :
    FragmentIn dimensions Face.setupWrites (fun v => Face.Raw C t V p s tp vp v ∧ Literals v) (Face.Input C t V p s tp vp)
      ⟨basisMeterSteps C+pointMeterSteps t,T,X⟩ := by
  apply runWithSpec (fun v h => Face.dimensions_path C t V h.1 h.2)
  rintro w fit v ⟨h,lit⟩
  obtain ⟨a,i,mat,fee,va,wb⟩ := basisMeterIn C cap rows pitch cells aw mw w fit v ⟨h.matrix,lit⟩
  have ra := h.keep va (by decide : widthWrites⊆Face.bankArea) (by decide)
  obtain ⟨b,j,point,jf,_⟩ := pointMeterIn t hi pt aw pw w fit a ⟨local_literals (va.mono (by decide : widthWrites⊆locals 153)) lit,
    ra.matrix.height,ra.pointPtr,ra.point⟩
  exact ⟨_,_,mat.seq point,Nat.add_le_add fee jf⟩

def childStartParts := [Layer.targetPoint,block [dec rank,mov target point,mov arena childArena],dimensions]

noncomputable def childStartWords {m r} (B : Mat m (r+1)) (i : ℕ) :=
  max (targetWords B i) (max (basisMeterWords (initCols B)) (pointMeterWords (targetValue B i)))

noncomputable def childStartSteps {m r} (B : Mat m (r+1)) (i : ℕ) :=
  targetSteps B i+(3+(basisMeterSteps (initCols B)+pointMeterSteps (targetValue B i)))

theorem childStartRun {m r p s vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (i ops pk : ℕ)
    (pitch : s≤T) (dimT : r+1≤T) (space : Layer.scratch tb m (r+1) n≤T) (aw : T.size≤X) (cw : childStartWords B i≤X)
    (w : Window) (top : T≤w.hi) (wx : X≤(w.env 0).width) (a : Memory) (h : Layer.Frame B V p s vp tb n a) (iv : a index.val=(i:ℤ))
    (cash : Ledger a ops pk) :
    let pt := pointAt tb (r+1) n
    let cp := Layer.scratch tb m (r+1) n
    let C := C5.initCols B
    let t := targetValue B i
    ∃ e k, Steps w (seqs childStartParts) a e k ∧ k≤childStartSteps B i ∧
      Walk.Arrangement C V p s pt vp cp (cp+r) ∧ UniformVEnumIn.enumPre C t V p s pt vp cp ops pk e ∧
      e Layer.parentTable.val=(tb:ℤ) ∧ e Layer.capacity.val=(n:ℤ) ∧ e Layer.outerWidth.val=(width B:ℤ) := by
  intro pt cp C t
  have p0 : tb≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have p1 : pt+2*m=cp := rfl
  have hi := h.base.data.tableHigh
  have ptT : pt+2*m≤T := space
  have num : max (targetWords B i) (max (basisMeterWords C) (pointMeterWords t))≤X := cw
  have fit : (⟨0,T,X⟩:Budget).fits w := ⟨top,wx⟩
  obtain ⟨b,kt,calcT,tf,ab,pointB⟩ := targetIn B V i pitch dimT ptT aw (by omega) w fit a ⟨h,iv⟩
  have hb := h.keep ab (by decide) (fun _ w => p0.trans (Finset.mem_Ico.mp w).1) (by decide)
  let os : Ops := [dec rank,mov target point,mov arena childArena]
  let c := evalBlock os b
  have bc := evalBlock_frame (ops := os) (m := b) (d := ({161,165,168} : Finset ℕ)) (by
    simp [os,dec,mov,rank,target,arena,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have rk : b 161=((r+1 : ℕ) : ℤ) := hb.base.mat.columns
  have tpB : b 212=(pt : ℤ) := hb.targetPtr
  have cpB : b 211=(cp : ℤ) := hb.child
  have desc : c rank.val=(r : ℤ) ∧ c target.val=(pt : ℤ) ∧ c arena.val=(cp : ℤ) := by
    simp [c,os,dec,mov,rank,target,arena,point,childArena,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,rk,tpB,cpB,hb.base.literals.1,hb.base.literals.2.1]
  have cd := hb.base.data.keep (bc.mono Finset.subset_union_left) (by decide) (H := ∅) (by simp)
  have mat : BasisAt (C5.initCols B) p s c := ⟨(bc _ (by decide)).trans hb.base.mat.height,desc.1,
    (bc _ (by decide)).trans hb.base.mat.first,(bc _ (by decide)).trans hb.base.mat.pitch,cd.matrixHigh,fun i j => cd.matrix i j.castSucc⟩
  have old : Face.Raw (C5.initCols B) t V p s pt vp c := ⟨mat,pointB.keep (by decide : 256≤257) (bc.mono (by decide)),
    desc.2.1,(bc _ (by decide)).trans hb.base.facets,(bc _ (by decide)).trans hb.base.count,cd.facetHigh,cd.list⟩

  have zeroW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have oneW : bits (1:ℤ)≤(w.env 0).width := (Nat.size_le_size (by omega : 1≤T)).trans (aw.trans wx)
  have rankW : bits ((r:ℤ)+1)≤(w.env 0).width := by
    have z : bits (((r+1:ℕ):ℤ))≤(w.env 0).width := (Nat.size_le_size dimT).trans (aw.trans wx)
    simpa only [Nat.cast_add,Nat.cast_one] using z
  have setup : safeBlock w os b := by
    have rd (k : ℕ) (le : k≤T) : addressBits k≤(w.env 0).width := (Nat.size_le_size le).trans (aw.trans wx)
    simp [os,dec,mov,target,point,arena,rank,childArena,zero,one,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,
      memoryAddresses,Op.eval,Finsupp.update_apply,rk,tpB,cpB,hb.base.literals.1,hb.base.literals.2.1,
      rd pt (by omega),rd cp space,zeroW,oneW,rankW] <;> omega
  obtain ⟨e,j,price,jf,ce,input⟩ := childMetersIn C t V (by omega : 257<pt) (by omega) (by omega) pitch ptT
    (fun i j => by have l := cd.before i j.castSucc; change p+i.val*s+2*j.val+1<tb at l; omega)
    aw (by omega) (by omega) w fit c ⟨old,local_literals (bc.mono (by decide : ({161,165,168}:Finset ℕ)⊆locals 169)) hb.base.literals⟩
  have lay : Walk.Arrangement C V p s pt vp cp (cp+r) :=
    ⟨by omega,fun i j => (cd.before i j.castSucc).trans_le (by omega),p1.le,cd.facetEnd.trans (by omega),le_rfl⟩
  have reg0 (q : MV.R) (free : q.val∉Layer.targetRegs) := ab q.val (by have := q.isLt; simp [MV.words,free]; omega)
  have money := Ledger.mk ((reg0 ledger (by decide)).trans cash.1) ((reg0 peak (by decide)).trans cash.2)
  refine ⟨_,_,calcT.seq ((Steps.block os setup).seq (price.seq (Steps.skip _ _))),?_,lay,
    ⟨input,(ce _ (by decide)).trans desc.2.2,(money.keep bc (by decide) (by decide)).keep ce (by decide) (by decide)⟩,
    (ce _ (by decide)).trans ((bc _ (by decide)).trans hb.parent),(ce _ (by decide)).trans ((bc _ (by decide)).trans hb.cap),
    (ce _ (by decide)).trans ((bc _ (by decide)).trans hb.width)⟩
  change kt≤targetSteps B i at tf
  change j≤basisMeterSteps C+pointMeterSteps t at jf
  change kt+(3+(j+0))≤targetSteps B i+(3+(basisMeterSteps C+pointMeterSteps t))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
