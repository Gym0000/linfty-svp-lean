import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTarget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def stableRegs : Finset ℕ := {44,45,46,160,162,164,166,167,202,203,206,207,208,211,212,213}
def activeRegs : Finset ℕ := stableRegs ∪ {152,161,186,187}

theorem Frame.resume {m r B V p s vp tb n a b R H} (h : @Frame m r B V p s vp tb n a) (fr : SameOutside (R∪H) a b)
    (bank : R⊆Face.bankArea) (upper : ∀ i∈H,tb ≤ i) (live : ∀ i∈stableRegs,i∉R)
    (rankB : b rank.val=((r+1 : ℕ) : ℤ)) (table : b MV.table.val=(tb : ℤ)) (slots : b MV.slots.val=(n : ℤ))
    (wb : b MV.wb.val=(C5.width B : ℤ)) : Frame B V p s vp tb n b := by
  have hi := h.base.data.tableHigh
  have reg (q : MV.R) (safe : q.val∈stableRegs) := fr q.val (Finset.notMem_union.mpr
    ⟨live _ safe,fun hit => by have := upper _ hit; have := q.isLt; omega⟩)
  have d := h.base.data.keep fr bank upper
  have mat : BasisAt B p s b := ⟨(reg rows (by decide)).trans h.base.mat.height,rankB,(reg MV.basis (by decide)).trans h.base.mat.first,
    (reg stride (by decide)).trans h.base.mat.pitch,d.matrixHigh,d.matrix⟩
  exact ⟨⟨d,mat,(reg facets (by decide)).trans h.base.facets,(reg count (by decide)).trans h.base.count,
    (reg 44 (by decide)).trans h.base.literals.1,(reg 45 (by decide)).trans h.base.literals.2.1,(reg 46 (by decide)).trans h.base.literals.2.2⟩,
    (reg parentTable (by decide)).trans h.parent,(reg capacity (by decide)).trans h.cap,(reg joined (by decide)).trans h.joinedPtr,
    (reg point (by decide)).trans h.targetPtr,(reg childArena (by decide)).trans h.child,(reg outerWidth (by decide)).trans h.width,
    ⟨(reg 202 (by decide)).trans h.height.num,(reg 203 (by decide)).trans h.height.den⟩,slots,table,wb⟩

theorem Frame.keep {m r B V p s vp tb n a b R H} (h : @Frame m r B V p s vp tb n a) (fr : SameOutside (R∪H) a b)
    (bank : R⊆Face.bankArea) (upper : ∀ i∈H,tb ≤ i) (live : ∀ i∈activeRegs,i∉R) : Frame B V p s vp tb n b := by
  have reg (q : MV.R) (safe : q.val∈activeRegs) := fr q.val (Finset.notMem_union.mpr
    ⟨live _ safe,fun hit => by have := upper _ hit; have := h.base.data.tableHigh; have := q.isLt; omega⟩)
  exact h.resume fr bank upper (fun i hi => live _ (Finset.mem_union_left _ hi)) ((reg rank (by decide)).trans h.base.mat.columns)
    ((reg MV.table (by decide)).trans h.table) ((reg MV.slots (by decide)).trans h.slots) ((reg MV.wb (by decide)).trans h.wb)

def childParts : List Text := [targetPoint,block [dec rank,mov target point,mov arena childArena],dimensions,Enum.body,
  block [mov list Enum.output,mov number Enum.length,inc rank],selectOuter]
def childRegs := targetRegs ∪ {161,165,168} ∪ Face.setupWrites ∪ Enum.bodyRegs ∪ {214,215} ∪ {186,187,152}
def childHeap (tb m r n : ℕ) := Finset.Ico (pointAt tb (r+1) n) (Enum.past (scratch tb m (r+1) n) m r)

set_option maxHeartbeats 900000 in
theorem child_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i : ℕ) (iv : a index.val=(i : ℤ))
    (ops pk : ℕ) (cash : Ledger a ops pk) :
    let cp := scratch tb m (r+1) n
    let dst := Enum.valuesBase cp m r (2^r)
    let run := C5.enumerate (C5.initCols B) V (targetValue B i)
    ∃ u, Physical (seqs childParts) a u ∧ SameOutside (childRegs∪childHeap tb m r n) a u ∧ Frame B V p s vp tb n u ∧
      u list.val=(dst : ℤ) ∧ u number.val=(run.out.length : ℤ) ∧ Packed u dst run.out ∧ Ledger u (ops+run.localOps) (max pk run.peak) := by
  intro cp dst run
  let pt := pointAt tb (r+1) n
  let t := targetValue B i
  let H := childHeap tb m r n
  let D := childRegs∪H
  have p0 : tb≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have p1 : pt+2*m=cp := rfl
  have p2 : cp≤Enum.past cp m r := by simp [Enum.past,Enum.valuesBase,Enum.firstSlot]; omega
  have hi := h.base.data.tableHigh
  have upper (j : ℕ) (mem : j∈H) : tb≤j := p0.trans (Finset.mem_Ico.mp mem).1
  have reg {Q : Finset ℕ} (low : Q⊆childRegs) : Q⊆D := low.trans Finset.subset_union_left
  obtain ⟨b,calcT,ab,pointB⟩ := target_path h i iv
  have begin : targetRegs∪words pt (2*m)⊆D := Finset.union_subset_union (by decide : targetRegs⊆childRegs) (by
    intro j hit; simp [words] at hit; apply Finset.mem_Ico.mpr; change pt≤j ∧ j<Enum.past cp m r; omega)
  have hb := h.keep ab (by decide) (fun _ w => p0.trans (Finset.mem_Ico.mp w).1) (by decide)
  let os : Ops := [dec rank,mov target point,mov arena childArena]
  let c := evalBlock os b
  obtain ⟨changeRank, bc⟩ := Physical.blockFrame os b {161,165,168}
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
  obtain ⟨e,price,ce,input⟩ := Face.dimensions_path _ t V old (local_literals (bc.mono (by decide : ({161,165,168} : Finset ℕ)⊆locals 169)) hb.base.literals)
  have lay : Walk.Arrangement (C5.initCols B) V p s pt vp cp (cp+r) :=
    ⟨by omega,fun i j => (cd.before i j.castSucc).trans_le (by omega),p1.le,cd.facetEnd.trans (by omega),le_rfl⟩
  have ac : SameOutside D a c := (ab.mono begin).trans (bc.mono (reg (by decide)))
  have ae := ac.trans (ce.mono (reg (by decide)))
  have reg0 (q : MV.R) (free : q.val∉targetRegs) := ab q.val (by have := q.isLt; simp [words,free]; omega)
  have cashB := Ledger.mk ((reg0 ledger (by decide)).trans cash.1) ((reg0 peak (by decide)).trans cash.2)
  obtain ⟨f,child,ef,loc,size,packed,bill⟩ := Enum.body_path input lay ((ce _ (by decide)).trans desc.2.2) ops pk
    ((cashB.keep bc (by decide) (by decide)).keep ce (by decide) (by decide))
  have efSub : Enum.bodyWrites cp m r⊆D := Finset.union_subset_union (by decide : Enum.bodyRegs⊆childRegs) (by
    intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact Finset.mem_Ico.mpr ⟨(by omega),up⟩)
  have af := ae.trans (ef.mono efSub)
  have known (q : MV.R) (free : q.val∉childRegs) := af q.val (Finset.notMem_union.mpr ⟨free,fun hit => by have := upper _ hit; have := q.isLt; omega⟩)
  have childReg (q : MV.R) (free : q.val∉Enum.bodyRegs) := ef q.val (by
    have := q.isLt; simp [Enum.bodyWrites,free]; omega)
  have rF : f 161=(r : ℤ) := (childReg rank (by decide)).trans ((ce _ (by decide)).trans desc.1)
  have dstF : f 198=(dst : ℤ) := loc
  have lenF : f 199=(run.out.length : ℤ) := size
  have oneF : f 45=1 := (known 45 (by decide)).trans h.base.literals.2.1
  have zeroF : f 44=0 := (known 44 (by decide)).trans h.base.literals.1
  let back : Ops := [mov list Enum.output,mov number Enum.length,inc rank]
  let g := evalBlock back f
  obtain ⟨save, fg⟩ := Physical.blockFrame back f {161,214,215}
  let select : Ops := [mov table parentTable,mov slots capacity,mov wb outerWidth,.const target 0]
  let u := evalBlock select g
  let Q : Finset ℕ := {152,165,186,187}
  obtain ⟨restore, gu⟩ := Physical.blockFrame select g Q
  have finish : SameOutside ({161,214,215} ∪ Q) f u := (fg.mono Finset.subset_union_left).trans (gu.mono Finset.subset_union_right)
  have out := af.trans (finish.mono (reg (by decide)))
  have rG : g 161=((r+1 : ℕ) : ℤ) ∧ g 214=(dst : ℤ) ∧ g 215=(run.out.length : ℤ) := by
    simp [g,back,mov,inc,zero,one,list,number,Enum.output,Enum.length,rank,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,dstF,lenF,rF,zeroF,oneF]
  have tbG : g 208=(tb : ℤ) := (fg _ (by decide)).trans ((known parentTable (by decide)).trans h.parent)
  have nG : g 207=(n : ℤ) := (fg _ (by decide)).trans ((known capacity (by decide)).trans h.cap)
  have wbG : g 206=(width B : ℤ) := (fg _ (by decide)).trans ((known outerWidth (by decide)).trans h.width)
  have zeroG : g 44=0 := (fg 44 (by decide)).trans zeroF
  have parent : Frame B V p s vp tb n u := by
    apply h.resume out (by decide) upper (by decide) ((gu _ (by decide)).trans rG.1)
    all_goals simp [u,select,mov,zero,table,slots,wb,target,parentTable,capacity,outerWidth,evalBlock,Named.Op.lower,bank,
      Op.eval,Finsupp.update_apply,tbG,nG,wbG,zeroG]
  exact ⟨_,calcT.seq (changeRank.seq (price.seq (child.seq (save.seq (restore.seq (Physical.skip _)))))),out,parent,
    (gu _ (by decide)).trans rG.2.1,(gu _ (by decide)).trans rG.2.2,packed.keep finish (by
      intro i hit x; have bank := (show ({161,214,215}∪Q : Finset ℕ)⊆Face.bankArea by decide) x
      have low := (Finset.mem_Ico.mp hit).1; have big : cp≤dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
      simp [Face.bankArea] at bank; omega),bill.keep finish (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
