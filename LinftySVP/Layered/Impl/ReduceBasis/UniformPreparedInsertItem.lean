import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertEnds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedProbeBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable def itemWords {m r} (B : Mat m (r+1)) (A : Table (r+1)) (i : ℕ) (x : Coeff r) (ops pk : ℕ) :=
  let z := Layer.joinedVector x i
  let K := Layer.entryFee B A z
  max (max (prepWords x i) (probeWords B A z (C5.parity z)))
    (max (billBudget K ops pk).width (max K.size (zwidth z)))

noncomputable def itemBudget {m r} (T : ℕ) (B : Mat m (r+1)) (A : Table (r+1)) (i : ℕ) (x : Coeff r) (ops pk : ℕ) :
    Budget := ⟨(C5.layerInsert B i A x).work/4-13,T,itemWords B A i x ops pk+T.size⟩

/-- Full insertion, including both occupied-slot comparisons, billing and
the conditional store. The older step debit applies to this very execution. -/
theorem insertItemIn {m r p s tb dp src T : ℕ} (B : Mat m (r+1)) (A : Table (r+1)) (i : ℕ)
    (x : Coeff r) (ops pk : ℕ) (room : ScoreRoom m (r+1) p s dp T)
    (dstEnd : dp+(r+1)≤T) (srcEnd : src=0 ∨ src+r≤T) (apart : src=0 ∨ src+r≤dp ∨ dp+r+1≤ src) :
    let z := Layer.joinedVector x i
    let result := C5.layerInsert B i A x
    FragmentIn Layer.insertBody (Layer.insertWrites B A z dp tb)
      (fun a => Layer.TableInput B A p s tb dp a ∧ a Layer.item.val=(src:ℤ) ∧ a Layer.index.val=(i:ℤ) ∧
        CoeffAt a src x ∧ Ledger a ops pk)
      (fun b => Slots.At result.out tb b ∧ Ledger b (ops+result.localOps) (max pk result.peak))
      (itemBudget T B A i x ops pk) := by
  intro z result
  apply runWithSpec (fun a h => Layer.insert_path h.1 x h.2.1 h.2.2.1 h.2.2.2.1 apart ops pk h.2.2.2.2)
  rintro w fit a ⟨h,ptr,idx,vec,cash⟩
  let K := Layer.entryFee B A z
  let X := (itemBudget T B A i x ops pk).width
  have parts : X=max (max (prepWords x i) (probeWords B A z (C5.parity z))) (max (billBudget K ops pk).width
    (max K.size (zwidth z)))+T.size := rfl
  have top : T≤w.hi := fit.1
  have wide : X≤(w.env 0).width := fit.2
  have addrW : T.size≤X := by omega
  obtain ⟨b,k,prep,_,ab,data,key,word⟩ := insertPrepIn (B := B) (A := A) x apart srcEnd dstEnd
    (by omega : prepWords x i+T.size≤X) w ⟨top,wide⟩ a ⟨h,ptr,idx,vec⟩
  have ab' := ab.mono (Finset.union_subset_union (by decide : Layer.prepInsertRegs⊆Layer.insertRegs) (by rfl))
  have hb := h.keep ab'
  obtain ⟨c,j,probe,_,bc,decision⟩ := probeIn z (C5.parity z) room dstEnd addrW (by omega) w ⟨top,wide⟩ b ⟨hb,data,key⟩
  have inject {W : Finset ℕ} (sub : W⊆Layer.insertRegs) : W⊆Layer.scratchWrites dp (r+1) := sub.trans Finset.subset_union_left
  have ac := ab'.trans (bc.mono (inject (by decide)))
  have hc := h.keep ac
  let e := evalBlock Layer.insertBill c
  have ce := evalBlock_frame (ops := Layer.insertBill) (m := c) (d := ({154}:Finset ℕ)) (by
    simp [Layer.insertBill,widthArg,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have baseW : c 152=(C5.width B:ℤ) := hc.width
  have digitW : c 140=(zwidth z:ℤ) := (bc 140 (by decide)).trans word
  have oldW : c 193=(Relax.priorWidth A[C5.parity z]?.join:ℤ) := decision.cost
  have arg : e widthArg.val=(K:ℤ) := by
    simp [e,Layer.insertBill,widthArg,wb,Relax.oldWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,baseW,digitW,oldW,K,Layer.entryFee]
  have read (j : ℕ) (hj : j≤K) : bits (j:ℤ) ≤ (w.env 0).width :=
    (Nat.size_le_size hj).trans ((by omega : K.size≤X).trans wide)
  have safeBill : safeBlock w Layer.insertBill c := by
    have cap := room.bank.trans top
    have sum : bits ((C5.width B:ℤ)+zwidth z) ≤ (w.env 0).width := by
      simpa only [Nat.cast_add] using read (C5.width B+zwidth z) (by dsimp [K,Layer.entryFee]; omega)
    simp [Layer.insertBill,widthArg,wb,Relax.oldWidth,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,baseW,digitW,oldW,sum,show addressBits (C5.width B)≤_ from read (C5.width B) (by dsimp [K,Layer.entryFee]; omega),
      show addressBits (zwidth z)≤_ from read (zwidth z) (by dsimp [K,Layer.entryFee]; omega),
      show addressBits (Relax.priorWidth A[C5.parity z]?.join)≤_ from read (Relax.priorWidth A[C5.parity z]?.join) (by dsimp [K,Layer.entryFee]; omega)] <;> omega
  have dpHigh : 257 < dp := by have := h.stored.above; have := h.tableBelow; omega
  have quiet (q : R) (free : q.val∉Layer.prepInsertRegs) := ab q.val (by have := q.isLt; simp [free,words]; omega)
  have before := ((Ledger.mk ((quiet ledger (by decide)).trans cash.1) ((quiet peak (by decide)).trans cash.2)).keep bc
    (by decide) (by decide)).keep ce (by decide) (by decide)
  obtain ⟨g,l,charge,_,eg,paid⟩ := chargeIn K ops pk w ⟨room.bank.trans top,(by omega : (billBudget K ops pk).width≤X).trans wide⟩ e
    ⟨arg,before,local_literals (ce.mono (by decide : ({154}:Finset ℕ)⊆locals 155)) hc.literals⟩
  have cg : SameOutside (({154}:Finset ℕ)∪billWrites) c g := (ce.mono Finset.subset_union_left).trans (eg.mono Finset.subset_union_right)
  have dg := (data.bank bc (by decide)).bank cg (by decide)
  obtain ⟨v,n,put,_,_⟩ := insertCommitIn (B := B) (A := A) z dstEnd addrW (by omega) w ⟨top,wide⟩ g
    ⟨h.keep (ac.trans (cg.mono (inject (by decide)))),dg,decision.keep cg (by decide) (by decide) (by decide)⟩
  have first := appendSteps (xs := Layer.prepParts) (ys := Layer.probeParts) prep probe
  have after : Steps w (seqs Layer.afterParts) c v _ := (Steps.block Layer.insertBill safeBill).seq (charge.seq (put.seq (Steps.skip _ _)))
  have path := appendSteps (xs := Layer.prepParts++Layer.probeParts) (ys := Layer.afterParts) first after
  have debit := Layer.insert_debit h x ptr idx vec apart ops pk cash
  rw [(Executed.of_steps (t := Layer.insertBody) path)] at debit
  exact ⟨v,_,path,by change _ ≤ (C5.layerInsert B i A x).work/4-13; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
