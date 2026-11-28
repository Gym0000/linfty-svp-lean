import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def repsEnd (tb m d n : ℕ) := max (top tb m d n) (scratch tb m d n+n*d)
def repsRegs := prepareRegs ∪ Slots.clearRegs ∪ billWrites ∪ {49,52,154,196,198,207,209,210,ctl} ∪ loopRegs ∪ Enum.collectRegs
def repsWrites (tb m d n : ℕ) := repsRegs ∪ Finset.Ico tb (repsEnd tb m d n)
def built {m r} (B : Mat m (r+1)) (V : List (Coeff r)) :=
  C5.layers B V (C5.layerFuel B) 0 (Array.replicate (2^(r+1)) none)

theorem reps_model {m r} (B : Mat m (r+1)) (V : List (Coeff r)) :
    let result := built B V
    C5.representatives B V=⟨tableValues result.out,4*2^(r+1)+arithmeticFee (width B)+result.localOps,[],max (width B) result.peak⟩ := by
  simp [C5.representatives,Bind.bind,Pure.pure,C5.paid,C5.arithmetic,built,empty_calls,Nat.add_assoc]

set_option maxHeartbeats 950000 in
theorem reps_path {m r B V p s vp tb a} (h : @Base m r B V p s vp tb a) (ptr : a arena.val=(tb : ℤ)) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let n := 2^(r+1)
    let cp := scratch tb m (r+1) n
    let result := C5.representatives B V
    ∃ u, Physical representatives a u ∧ SameOutside (repsWrites tb m (r+1) n) a u ∧
      u Enum.output.val=(cp : ℤ) ∧ u Enum.length.val=(result.out.length : ℤ) ∧ Packed u cp result.out ∧
      Ledger u (ops+result.localOps) (max pk result.peak) ∧ BasisAt B p s u ∧ Literals u ∧ u wb.val=(width B : ℤ) := by
  intro n cp result
  let D := repsWrites tb m (r+1) n
  have hi := h.data.tableHigh
  have order : tb+n*((r+1)+1)≤cp := by dsimp [cp,scratch]; omega
  have endAt := end_bounds tb m r n
  have push {K : Finset ℕ} (sub : K ⊆ ({49,52,154,196,198,207,209,210,ctl} : Finset ℕ) ∪ billWrites) : K⊆D := by
    apply sub.trans (Finset.Subset.trans _ Finset.subset_union_left)
    intro j hit; simp only [repsRegs,Finset.mem_union] at hit ⊢; tauto
  obtain ⟨b,pow,ab,capacityB⟩ := powerTwo_path rank capacity (r+1) a h.mat.columns h.literals (by decide) (by decide)
  have hb : Base B V p s vp tb b := ⟨h.data.keep (H := ∅) (ab.mono Finset.subset_union_left) (by decide) (by simp),
    h.mat.keepBank ab (by decide) (by decide),(ab _ (by decide)).trans h.facets,(ab _ (by decide)).trans h.count,
    local_literals (ab.mono (by decide : ({52,capacity.val,ctl} : Finset ℕ)⊆locals 208)) h.literals⟩
  obtain ⟨c,prep,bc,frame,fuel⟩ := prepare_path hb n ((ab _ (by decide)).trans ptr) capacityB
  have prepSub : prepareRegs∪prepareHeap tb m (r+1) n⊆D := Finset.union_subset_union (show prepareRegs⊆repsRegs by intro j hit; simp [repsRegs,hit])
    (Finset.Ico_subset_Ico (by change tb≤cp; omega) (endAt.1.trans (le_max_left ..)))
  obtain ⟨e,clear,ce,empty⟩ := Slots.clear_path tb (r+1) n c hi frame.table frame.base.mat.columns frame.slots frame.base.literals
  have tags := Slots.tag_sub tb (r+1) n
  have he := frame.keep ce (by decide) (fun _ hit => (Finset.mem_Ico.mp (tags hit)).1) (by decide)
  have clearSub : Slots.clearRegs∪Slots.tagCells tb (r+1) n⊆D := Finset.union_subset_union (show Slots.clearRegs⊆repsRegs by intro j hit; simp [repsRegs,hit])
    (tags.trans (Finset.Ico_subset_Ico le_rfl (order.trans ((Nat.le_add_right cp (n*(r+1))).trans (le_max_right ..)))))
  have preReg := registersBelow bc (by change 256≤cp; omega)
  have clearReg := registersOutside ce (fun j hit => by have := (Finset.mem_Ico.mp (tags hit)).1; omega)
  have oldOps : e 216=(ops : ℤ) := (clearReg ledger (by decide)).trans ((preReg ledger (by decide)).trans ((ab _ (by decide)).trans cash.1))
  have oldPk : e 217=(pk : ℤ) := (clearReg peak (by decide)).trans ((preReg peak (by decide)).trans ((ab _ (by decide)).trans cash.2))
  let os : Ops := [.add aux capacity capacity,.add aux aux aux,.add ledger ledger aux,mov widthArg outerWidth]
  let f := evalBlock os e
  obtain ⟨init, ef⟩ := Physical.blockFrame os e {49,154,216}
  have cap : e 207=(n : ℤ) := he.cap
  have wB : e 206=(width B : ℤ) := he.width
  have cost : Ledger f (ops+4*n) pk := by
    refine ⟨?_,(ef _ (by decide)).trans oldPk⟩
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,oldOps,cap]; ring
  have val : f widthArg.val=(width B : ℤ) := by
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wB,he.base.literals.1]
  obtain ⟨g,bill,fg,paid⟩ := charge_path f _ _ _ val cost (local_literals (ef.mono (by decide : ({49,154,216} : Finset ℕ)⊆locals 217)) he.base.literals)
  let setOps : Ops := [mov remaining Height.fuel,.const index 0]
  let k := evalBlock setOps g
  obtain ⟨set, gk⟩ := Physical.blockFrame setOps g {209,210}
  let R := ({49,154,216} : Finset ℕ)∪billWrites∪{209,210}
  have ek : SameOutside R e k := ((ef.mono (by decide)).trans (fg.mono (by decide))).trans (gk.mono (by decide))
  have fuelG : g 230=(C5.layerFuel B : ℤ) := (fg _ (by decide)).trans ((ef _ (by decide)).trans ((clearReg Height.fuel (by decide)).trans fuel))
  have zg := (fg 44 (by decide)).trans ((ef 44 (by decide)).trans he.base.literals.1)
  have start : k index.val=0 ∧ k remaining.val=(C5.layerFuel B : ℤ) := by
    simp [k,setOps,index,remaining,Height.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fuelG,zg]
  have hk := he.keep (H := ∅) (ek.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  obtain ⟨v,go,kv,hv,table,size,charged⟩ := loop_path hk (C5.layerFuel B) 0 (Array.replicate n none)
    (empty.keep ek (by decide)) (by simp) _ _ start.1 start.2 (paid.keep gk (by decide) (by decide))
  let op' := mov Enum.output childArena
  let w := (op'.lower bank 0).eval v false
  obtain ⟨output, vw⟩ := Physical.atomFrame op' v 198
  have loc : w Enum.output.val=(cp : ℤ) := by
    have b : v 211=(cp : ℤ) := hv.child
    simp [w,op',mov,Enum.output,childArena,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,b,hv.base.literals.1]
  let s := built B V
  change s.out.size=n at size
  have zz := local_literals (vw.mono (by decide : ({198} : Finset ℕ)⊆locals 199)) hv.base.literals
  obtain ⟨u,collect,wu,len,list⟩ := Enum.collect_path s.out tb cp w (table.keep vw (by decide)) (by simpa [size] using order)
    ((vw _ (by decide)).trans hv.table) loc ((vw _ (by decide)).trans hv.base.mat.columns) (size ▸ (vw _ (by decide)).trans hv.slots)
    zz
  have loopSub : loopWrites tb m r n⊆D := Finset.union_subset_union (show loopRegs⊆repsRegs by intro j hit; simp [repsRegs,hit])
    (Finset.Ico_subset_Ico le_rfl (endAt.2.trans (le_max_left ..)))
  have endSub : Enum.collectRegs∪words cp (s.out.size*(r+1))⊆D := by
    rw [size]; exact Finset.union_subset_union Finset.subset_union_right (Finset.Ico_subset_Ico (by omega) (le_max_right ..))
  have ae := ((ab.mono (push (by decide))).trans (bc.mono prepSub)).trans (ce.mono clearSub)
  have ku := ((kv.mono loopSub).trans (vw.mono (push (by decide)))).trans (wu.mono endSub)
  have au := (ae.trans (ek.mono (push (by decide)))).trans ku
  have lastReg := registersBelow wu (by omega)
  have rwMat := hv.base.mat.keepBank vw (by decide) (by decide)
  have finalMat := Height.keep_basis_below rwMat hv.base.data.before hi wu (by decide) (by decide)
    (fun _ hit => (show tb≤cp by omega).trans (Finset.mem_Ico.mp hit).1)
  rw [show result=C5.representatives B V from rfl,reps_model]
  refine ⟨u,pow.seq (prep.seq (clear.seq (init.seq (bill.seq (set.seq (go.seq (output.seq (collect.seq (Physical.skip _))))))))),au,
    (lastReg Enum.output (by decide)).trans loc,len,list,?_,finalMat,⟨(lastReg 44 (by decide)).trans zz.1,
    (lastReg 45 (by decide)).trans zz.2.1,(lastReg 46 (by decide)).trans zz.2.2⟩,
    (lastReg wb (by decide)).trans ((vw _ (by decide)).trans hv.wb)⟩
  have cashU := Ledger.mk ((lastReg ledger (by decide)).trans ((vw _ (by decide)).trans charged.1)) ((lastReg peak (by decide)).trans ((vw _ (by decide)).trans charged.2))
  simpa only [s,built,n,Nat.add_assoc,max_assoc] using cashU

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
