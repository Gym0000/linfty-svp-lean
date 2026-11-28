import LinftySVP.Layered.Impl.ReduceBasis.MVLayerStore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def prepParts := joinParts++[keyOf joined Relax.key,coeffWidth joined 140]
def prepInsertRegs := joinRegs ∪ keyWrites Relax.key ∪ insert 140 (locals 67)
def insertBill : Ops := [.add widthArg wb 140,.add widthArg widthArg Relax.oldWidth]
def afterParts := [block insertBill,charge,.ifPos Relax.improve writeSettled .skip]
def insertWrites {m d} (B : Mat m d) (A : Table d) (z : Coeff d) (dp tb : ℕ) :=
  scratchWrites dp d ∪ commitRegs B A z tb

theorem prep_insert {m r B A p s tb dp a} (h : @TableInput m (r+1) B A p s tb dp a) {src n : ℕ} (x : Coeff r)
    (ptr : a item.val=(src : ℤ)) (coord : a index.val=(n : ℤ)) (vec : CoeffAt a src x)
    (apart : src=0 ∨ src+r ≤ dp ∨ dp+r+1 ≤ src) :
    let z := joinedVector x n
    ∃ c, Physical (seqs prepParts) a c ∧ SameOutside (prepInsertRegs ∪ words dp (r+1)) a c ∧
      CoeffAt c dp z ∧ c Relax.key.val=(C5.parity z : ℤ) ∧ c 140=(zwidth z : ℤ) := by
  intro z
  have high : 257 < dp := by have := h.stored.above; have := h.tableBelow; omega
  obtain ⟨b,join,ab,data⟩ := join_path x dp src n a high h.dest ptr coord h.matrix.columns h.literals vec apart
  have hb := h.keep (ab.mono (Finset.union_subset_union (by decide : joinRegs⊆insertRegs) (by rfl)))
  obtain ⟨e,key,be,j⟩ := key_path z joined Relax.key dp b high hb.dest hb.matrix.columns hb.literals
    (data.elim (fun h => by omega) And.right)
  have he := hb.keep (be.mono ((show keyWrites Relax.key⊆insertRegs by decide).trans Finset.subset_union_left))
  have ze := data.bank be (by decide)
  obtain ⟨c,wide,ec,zw⟩ := coeffWidth_path joined 140 dp z e (by decide) (by decide) (by decide) (by decide)
    he.literals he.matrix.columns he.dest ze
  let D := prepInsertRegs∪words dp (r+1)
  have push {W : Finset ℕ} (sub : W⊆prepInsertRegs) : W⊆D := sub.trans Finset.subset_union_left
  have fr : SameOutside D a c := ((ab.mono (Finset.union_subset_union (by decide : joinRegs⊆prepInsertRegs) (by rfl))).trans
    (be.mono (push (by decide)))).trans (ec.mono (push (by decide)))
  exact ⟨_,Physical.append (xs := joinParts) (ys := [keyOf joined Relax.key,coeffWidth joined 140]) join (key.seq (wide.seq (Physical.skip _))),
    fr,ze.bank ec (by decide),(ec _ (by decide)).trans j,zw⟩

theorem insert_path {m r B A p s tb dp a} (h : @TableInput m (r+1) B A p s tb dp a) {src n : ℕ} (x : Coeff r)
    (ptr : a item.val=(src : ℤ)) (coord : a index.val=(n : ℤ)) (vec : CoeffAt a src x)
    (apart : src=0 ∨ src+r ≤ dp ∨ dp+r+1 ≤ src) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let r := C5.layerInsert B n A x
    ∃ b, Physical insertBody a b ∧ SameOutside (insertWrites B A (joinedVector x n) dp tb) a b ∧
      Slots.At r.out tb b ∧ Ledger b (ops+r.localOps) (max pk r.peak) := by
  intro result
  let z := joinedVector x n
  have high : 257 < dp := by have := h.stored.above; have := h.tableBelow; omega
  obtain ⟨b,prep,ab,data,key,word⟩ := prep_insert h x ptr coord vec apart
  have ab' := ab.mono (Finset.union_subset_union (by decide : prepInsertRegs⊆insertRegs) (by rfl))
  obtain ⟨c,inspect,bc,decision⟩ := decision_path (h.keep ab') z (C5.parity z) data key
  have reg {W : Finset ℕ} (sub : W⊆insertRegs) : W⊆scratchWrites dp (r+1) := sub.trans Finset.subset_union_left
  have ac := ab'.trans (bc.mono (reg (by decide)))
  have hc := h.keep ac
  let e := evalBlock insertBill c
  obtain ⟨sum, ce⟩ := Physical.blockFrame insertBill c {154}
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
  let D := insertWrites B A z dp tb
  have frame : SameOutside D a u := (ag.mono Finset.subset_union_left).trans (gu.mono Finset.subset_union_right)
  have safe (q : R) (free : q.val∉writeRegs) : q.val∉commitRegs B A z tb := by
    apply Finset.notMem_union.mpr; refine ⟨free,?_⟩
    split
    · simp [words,Slots.atIndex]; have := q.isLt; have := h.stored.above; omega
    · simp
  have endRun : Physical (seqs afterParts) c u := sum.seq (fee.seq (store.seq (Physical.skip _)))
  have path := Physical.append (xs := prepParts++probeParts) (ys := afterParts)
    (Physical.append (xs := prepParts) (ys := probeParts) prep inspect) endRun
  exact ⟨_,path,frame,by simpa only [result,insert_model,C5.arithmetic,z] using table,by
    simpa only [result,insert_model,C5.arithmetic,z] using paid.keep gu (safe ledger (by decide)) (safe peak (by decide))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
