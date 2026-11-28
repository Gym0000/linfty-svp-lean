import LinftySVP.Layered.Impl.ReduceBasis.MVLayerProbeDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertPartsDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

/-- The dense probes that evaluate a new and a resident vector, measure
coefficients and copy the accepted vector fit in a quarter of the debit,
including when the coefficient expression requires twice the input width. -/
theorem two_scores_debit (m d W : ℕ) (rows : m≤W) (dim : d≤W) (floor : 3≤W) :
    4*(150+50*d+4*SlideMemory.vectorFee d (2*W)+2*scoreTime m d (2*W)) ≤ arithmeticFee W := by
  have upper : 150+50*d+4*SlideMemory.vectorFee d (2*W)+2*scoreTime m d (2*W) ≤
      150+50*W+4*SlideMemory.vectorFee W (2*W)+2*scoreTime W W (2*W) := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost,scoreTime,rowTime,rowOperandLimit,scoreOperandLimit,scoreWidth,residualWidth,rowWidth]; gcongr
  apply (Nat.mul_le_mul_left _ upper).trans
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le floor
  dsimp only [SlideMemory.vectorFee,SlideMeasure.cost,scoreTime,rowTime,rowOperandLimit,scoreOperandLimit,scoreWidth,residualWidth,rowWidth,arithmeticFee]
  ring_nf; omega

theorem scoreTime_mono {m d u v} (le : u≤v) : scoreTime m d u ≤ scoreTime m d v := by
  dsimp only [scoreTime,rowTime,rowOperandLimit,scoreOperandLimit,scoreWidth,residualWidth,rowWidth]; gcongr

namespace Layer
set_option maxRecDepth 12000

theorem insert_debit {m r B A p s tb dp a} (h : @TableInput m (r+1) B A p s tb dp a) {src n : ℕ} (x : Coeff r)
    (ptr : a item.val=(src : ℤ)) (coord : a index.val=(n : ℤ)) (vec : CoeffAt a src x)
    (apart : src=0 ∨ src+r ≤ dp ∨ dp+r+1 ≤ src) (ops pk : ℕ) (cash : Ledger a ops pk) :
    4*(13+Executed.count insertBody a) ≤ (C5.layerInsert B n A x).work := by
  let z := joinedVector x n
  have high : 257 < dp := by have := h.stored.above; have := h.tableBelow; omega
  obtain ⟨b,prep,ab,data,key,word⟩ := prep_insert h x ptr coord vec apart
  have ab' := ab.mono (Finset.union_subset_union (by decide : prepInsertRegs⊆insertRegs) (by rfl))
  have hb := h.keep ab'
  obtain ⟨c,inspect,bc,decision⟩ := decision_path hb z (C5.parity z) data key
  have reg {W : Finset ℕ} (sub : W⊆insertRegs) : W⊆scratchWrites dp (r+1) := sub.trans Finset.subset_union_left
  have ac := ab'.trans (bc.mono (reg (by decide)))
  have hc := h.keep ac
  let e := evalBlock insertBill c
  have sum := Physical.blockRun insertBill c (by simp [insertBill,Named.Op.lower])
  have ce := evalBlock_frame (ops := insertBill) (m := c) (d := ({154} : Finset ℕ)) (by
    simp [insertBill,widthArg,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have wB : c 152=(C5.width B : ℤ) := hc.width
  have wz : c 140=(zwidth z : ℤ) := (bc 140 (by decide)).trans word
  have ow : c 193=(Relax.priorWidth A[C5.parity z]?.join : ℤ) := decision.cost
  have arg : e widthArg.val=(entryFee B A z : ℤ) := by
    simp [e,insertBill,widthArg,wb,Relax.oldWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wB,wz,ow,entryFee]
  have quiet (q : R) (free : q.val∉prepInsertRegs) := ab q.val (by have := q.isLt; simp [free,words]; omega)
  have before := ((Ledger.mk ((quiet ledger (by decide)).trans cash.1) ((quiet peak (by decide)).trans cash.2)).keep bc
    (by decide) (by decide)).keep ce (by decide) (by decide)
  obtain ⟨g,fee,eg,paid⟩ := charge_path e _ ops pk arg before (local_literals (ce.mono (by decide : ({154} : Finset ℕ)⊆locals 155)) hc.literals)
  have cg : SameOutside (({154} : Finset ℕ)∪billWrites) c g := (ce.mono Finset.subset_union_left).trans (eg.mono Finset.subset_union_right)
  have ag := ac.trans (cg.mono (reg (by decide)))
  have dg := (data.bank bc (by decide)).bank cg (by decide)
  obtain ⟨u,store,gu,table⟩ := commit_path (h.keep ag) z dg (decision.keep cg (by decide) (by decide) (by decide))
  let K := entryFee B A z
  have kB : C5.width B≤K := by dsimp [K,entryFee]; omega
  have kw : zwidth z≤K := by dsimp [K,entryFee]; omega
  have old : Relax.priorWidth A[C5.parity z]?.join≤K := by dsimp [K,entryFee]; omega
  have prepare := prep_count h x ptr coord vec apart
  change Executed.count (seqs prepParts) a ≤ 27+20*r+SlideMemory.vectorFee (r+1) (zwidth z) at prepare
  have visit := decision_count hb z (C5.parity z) data key K kB kw old
  have wc := commit_count (h.keep ag) z dg (decision.keep cg (by decide) (by decide) (by decide))
  have ledgerCost := Executed.straight_bound fee (k := 11) rfl
  let endRun := store.seq (Physical.skip _)
  let billed := fee.seq endRun
  let after := sum.seq billed
  let start := Physical.append (xs := prepParts) (ys := probeParts) prep inspect
  have count : Executed.count insertBody a ≤ 27+20*r+SlideMemory.vectorFee (r+1) (zwidth z)+
      (19+SlideMemory.vectorFee (r+1) K+2*scoreTime m (r+1) K)+(2+11+(8+11*(r+1))) := by
    change Executed.count (seqs ((prepParts++probeParts)++afterParts)) a ≤ _
    rw [Executed.append_count (xs := prepParts++probeParts) (ys := afterParts) start after,
      Executed.append_count (xs := prepParts) (ys := probeParts) prep inspect]
    change _+Executed.count (.seq (block insertBill) (.seq charge (.seq (.ifPos Relax.improve writeSettled .skip) .skip))) c ≤ _
    rw [Executed.seq sum billed,Executed.seq fee endRun,Executed.seq store (Physical.skip _),Executed.skip,
      Executed.block insertBill c (by simp [insertBill,Named.Op.lower])]
    change _+(2+(_+(_+0))) ≤ _; omega
  have twice : K≤2*K := by omega
  have vec1 : SlideMemory.vectorFee (r+1) (zwidth z) ≤ SlideMemory.vectorFee (r+1) (2*K) := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr; omega
  have vec2 : SlideMemory.vectorFee (r+1) K ≤ SlideMemory.vectorFee (r+1) (2*K) := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr
  have sc := scoreTime_mono (m := m) (d := r+1) twice
  have cap := two_scores_debit m (r+1) K (by unfold C5.width at kB; omega) (by unfold C5.width at kB; omega)
    (by dsimp [K,entryFee,C5.width,zwidth]; omega)
  rw [insert_model]; change 4*(13+Executed.count insertBody a)≤arithmeticFee K
  omega

end Layer
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
