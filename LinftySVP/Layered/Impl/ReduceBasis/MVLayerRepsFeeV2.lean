import LinftySVP.Layered.Impl.ReduceBasis.MVLayerLoopFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepresentatives
import LinftySVP.Layered.Impl.ReduceBasis.MVRankRepsFeesV2

/-! The representatives shell (round 8): `powerTwo`, `prepare` (layout,
basis width, `Height.code`, outer selection), the first clear, the charge,
the layer loop and the final collect, at the actual count along the same run
as `reps_path`. The clear and the first done header are the `initialScans`
allowance; `Height.code` takes half of `arithmeticFee (width B)` and the
remaining fixed and polynomial terms fit the other half; the loop and the
collect are `repeat_count`. This closes `Rank.RepsFees` for every full-rank
basis, so `BasicResources` reduces to `TailEnvelope` alone. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

theorem width_sixteenth {m r} (B : Mat m (r+1)) :
    16*((29+5*m.size+5*(r+1).size+(10+(34+5*C5.width B)*(r+1))*m)+(5*(r+1)+30)) ≤ arithmeticFee (C5.width B) := by
  let s := C5.width B
  have mr : m ≤ s := by dsimp [s,C5.width]; omega
  have d : r+1 ≤ s := by dsimp [s,C5.width]; omega
  have big : 2 ≤ s := by dsimp [s,C5.width]; omega
  have ms : m.size ≤ s := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans mr
  have rs : (r+1).size ≤ s := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans d
  calc
    _ ≤ 16*((29+5*s+5*s+(10+(34+5*s)*s)*s)+(5*s+30)) := by gcongr
    _ ≤ arithmeticFee s := by
      dsimp only [arithmeticFee]; obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le big; rw [e]; ring_nf; omega

theorem prepare_count {m r B V p s vp tb a} (h : @Base m r B V p s vp tb a) (n : ℕ)
    (ptr : a arena.val=(tb : ℤ)) (num : a capacity.val=(n : ℤ)) (rk : FullColRank B) :
    2*Executed.count prepare a ≤
      2*(13+(29+5*m.size+5*(r+1).size+(10+(34+5*C5.width B)*(r+1))*m))+arithmeticFee (C5.width B) := by
  let d := r+1
  let cp := scratch tb m d n
  have lo : tb≤cp := by dsimp [cp,scratch]; omega
  have hc : 257<cp := h.data.tableHigh.trans_le lo
  obtain ⟨b,address,ab,parent,join,pointB,child⟩ := addressPath m d tb n a ptr h.mat.height h.mat.columns num h.literals
  have matB := h.mat.keepBank ab (by decide) (by decide)
  have litB := local_literals (ab.mono (show addressRegs⊆locals 214 by decide)) h.literals
  obtain ⟨c,width,bc,wB⟩ := basisWidth_path B p s b matB litB
  have widthC := basisWidth_count B p s b matB litB
  let os : Ops := [mov outerWidth wb,mov arena childArena]
  let e := evalBlock os c
  have setup := Physical.blockRun os c (by simp [os,mov,Named.Op.lower])
  have ce := evalBlock_frame (ops := os) (m := c) (d := ({168,206} : Finset ℕ)) (by
    simp [os,mov,outerWidth,arena,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let R₁ := addressRegs ∪ widthWrites ∪ ({168,206} : Finset ℕ)
  have ae : SameOutside R₁ a e := ((ab.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  have le := local_literals (ae.mono (by decide : R₁⊆locals 214)) h.literals
  have lc := local_literals (bc.mono (by decide : widthWrites⊆locals 153)) litB
  have childC : c 211=(cp : ℤ) := (bc _ (by decide)).trans child
  have heap : e arena.val=(cp : ℤ) := by
    simp [e,os,mov,outerWidth,wb,arena,childArena,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lc.1,childC]
  have matE := h.mat.keepBank ae (by decide) (by decide)
  obtain ⟨f,calcH,ef,ret,lf,square,fuel⟩ := Height.path B p s cp e matE heap hc
    (fun i j => (h.data.before i j).trans_le lo) le
  have heightC := Height.code_debit B rk e matE heap hc (fun i j => (h.data.before i j).trans_le lo) le
  let endOps : Ops := [mov table parentTable,mov slots capacity,mov wb outerWidth,.const target 0]
  have last := Physical.blockRun endOps f (by simp [endOps,mov,Named.Op.lower])
  have layC : Executed.count layout a=7 := Executed.block _ a (by simp [mov,Named.Op.lower])
  change 2*Executed.count (.seq layout (.seq basisWidth (.seq (block os) (.seq Height.code (.seq (block endOps) .skip))))) a ≤ _
  rw [Executed.seq address (width.seq (setup.seq (calcH.seq (last.seq (Physical.skip _))))),
    Executed.seq width (setup.seq (calcH.seq (last.seq (Physical.skip _)))),
    Executed.seq setup (calcH.seq (last.seq (Physical.skip _))),
    Executed.seq calcH (last.seq (Physical.skip _)),Executed.seq last (Physical.skip _),Executed.skip,
    Executed.block os c (by simp [os,mov,Named.Op.lower]),Executed.block endOps f (by simp [endOps,mov,Named.Op.lower]),layC]
  change 2*(7+(_+(2+(_+(4+0))))) ≤ _
  omega

theorem reps_work {m r} (B : Mat m (r+1)) (V : List (Coeff r)) :
    (C5.representatives B V).work=4*2^(r+1)+arithmeticFee (C5.width B)+(built B V).work := by
  rw [reps_model]
  simp [Run.work,built,empty_calls]

theorem reps_count {m r B V p s vp tb a} (h : @Base m r B V p s vp tb a) (ptr : a arena.val=(tb : ℤ)) (ops pk : ℕ)
    (cash : Ledger a ops pk) (rk : FullColRank B) (facets : Facets (initCols B) V) :
    Executed.count representatives a ≤ (C5.representatives B V).work+SlideOracleV2.initialScans (r+1) := by
  let n := 2^(r+1)
  let cp := scratch tb m (r+1) n
  have hi := h.data.tableHigh
  have order : tb+n*((r+1)+1)≤cp := by dsimp [cp,scratch]; omega
  obtain ⟨b,pow,ab,capacityB⟩ := powerTwo_path rank capacity (r+1) a h.mat.columns h.literals (by decide) (by decide)
  have powC := powerTwo_count rank capacity (r+1) a h.mat.columns h.literals (by decide) (by decide)
  have hb : Base B V p s vp tb b := ⟨h.data.keep (H := ∅) (ab.mono Finset.subset_union_left) (by decide) (by simp),
    h.mat.keepBank ab (by decide) (by decide),(ab _ (by decide)).trans h.facets,(ab _ (by decide)).trans h.count,
    local_literals (ab.mono (by decide : ({52,capacity.val,ctl} : Finset ℕ)⊆locals 208)) h.literals⟩
  obtain ⟨c,prep,bc,frame,fuel⟩ := prepare_path hb n ((ab _ (by decide)).trans ptr) capacityB
  have prepC := prepare_count hb n ((ab _ (by decide)).trans ptr) capacityB rk
  obtain ⟨e,clear,ce,empty⟩ := Slots.clear_path tb (r+1) n c hi frame.table frame.base.mat.columns frame.slots frame.base.literals
  have clearC := ScanCharge.clear_count tb (r+1) n c hi
    ⟨frame.table,frame.base.mat.columns,frame.slots,frame.base.literals.1,frame.base.literals.2.1⟩
  have tags := Slots.tag_sub tb (r+1) n
  have he := frame.keep ce (by decide) (fun _ hit => (Finset.mem_Ico.mp (tags hit)).1) (by decide)
  have preReg (q : R) (free : q.val∉prepareRegs) := bc q.val (Finset.notMem_union.mpr ⟨free,fun x => by
    have lo := (Finset.mem_Ico.mp x).1; change cp≤q.val at lo; have := q.isLt; omega⟩)
  have clearReg (q : R) (free : q.val∉Slots.clearRegs) := ce q.val (Finset.notMem_union.mpr ⟨free,fun x => by
    have lo := (Finset.mem_Ico.mp (tags x)).1; have := q.isLt; omega⟩)
  have oldOps : e 216=(ops : ℤ) := (clearReg ledger (by decide)).trans ((preReg ledger (by decide)).trans ((ab _ (by decide)).trans cash.1))
  have oldPk : e 217=(pk : ℤ) := (clearReg peak (by decide)).trans ((preReg peak (by decide)).trans ((ab _ (by decide)).trans cash.2))
  let os : Ops := [.add aux capacity capacity,.add aux aux aux,.add ledger ledger aux,mov widthArg outerWidth]
  let f := evalBlock os e
  have init := Physical.blockRun os e (by simp [os,mov,Named.Op.lower])
  have ef := evalBlock_frame (ops := os) (m := e) (d := ({49,154,216} : Finset ℕ)) (by simp [os,mov,aux,widthArg,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have cap : e 207=(n : ℤ) := he.cap
  have wB : e 206=(width B : ℤ) := he.width
  have cost : Ledger f (ops+4*n) pk := by
    refine ⟨?_,(ef _ (by decide)).trans oldPk⟩
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,oldOps,cap]; ring
  have val : f widthArg.val=(width B : ℤ) := by
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wB,he.base.literals.1]
  obtain ⟨g,bill,fg,paid⟩ := charge_path f _ _ _ val cost (local_literals (ef.mono (by decide : ({49,154,216} : Finset ℕ)⊆locals 217)) he.base.literals)
  have billC : Executed.count charge f ≤ 11 := Executed.straight_bound bill (by rfl)
  let setOps : Ops := [mov remaining Height.fuel,.const index 0]
  let k := evalBlock setOps g
  have set := Physical.blockRun setOps g (by simp [setOps,mov,Named.Op.lower])
  have gk := evalBlock_frame (ops := setOps) (m := g) (d := ({209,210} : Finset ℕ)) (by simp [setOps,mov,index,remaining,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let R := ({49,154,216} : Finset ℕ)∪billWrites∪{209,210}
  have ek : SameOutside R e k := ((ef.mono (by decide)).trans (fg.mono (by decide))).trans (gk.mono (by decide))
  have fuelG : g 230=(C5.layerFuel B : ℤ) := (fg _ (by decide)).trans ((ef _ (by decide)).trans ((clearReg Height.fuel (by decide)).trans fuel))
  have zg := (fg 44 (by decide)).trans ((ef 44 (by decide)).trans he.base.literals.1)
  have start : k index.val=0 ∧ k remaining.val=(C5.layerFuel B : ℤ) := by
    simp [k,setOps,index,remaining,Height.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fuelG,zg]
  have hk := he.keep (H := ∅) (ek.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  have emptyK := empty.keep ek (by decide)
  have cashK := paid.keep gk (by decide) (by decide)
  obtain ⟨v,go,kv,hv,table,size,charged⟩ := loop_path hk (C5.layerFuel B) 0 (Array.replicate n none)
    emptyK (by simp) _ _ start.1 start.2 cashK
  have L1 : C5.layerFuel B=(C5.layerFuel B-1)+1 := by unfold C5.layerFuel; omega
  have fuelK : k remaining.val=((C5.layerFuel B-1+1 : ℕ) : ℤ) := by rw [← L1]; exact start.2
  obtain ⟨v',rep,_,_,_,_,_⟩ := repeat_path hk (C5.layerFuel B-1) 0 (Array.replicate n none) emptyK (by simp) _ _ start.1 fuelK cashK
  have pos : 0<k remaining.val := by rw [fuelK]; positivity
  have loopC : Executed.count loop k=1+Executed.count repeatText k := Executed.yes pos rep
  have repC := repeat_count hk rk facets rfl (C5.layerFuel B-1) 0 (Array.replicate n none) emptyK (by simp) _ _ start.1 fuelK
    cashK (by omega)
  rw [← L1] at repC
  change _+_ ≤ (built B V).work+_ at repC
  let op' := mov Enum.output childArena
  let w := (op'.lower bank 0).eval v false
  have output := Physical.instruction op' v (by simp [op',mov,Named.Op.lower])
  have vw : SameOutside {198} v w := (SameOutside.refl _ _).update (by decide : 198∈({198} : Finset ℕ)) _
  have loc : w Enum.output.val=(cp : ℤ) := by
    have b : v 211=(cp : ℤ) := hv.child
    simp [w,op',mov,Enum.output,childArena,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,b,hv.base.literals.1]
  let s := built B V
  change s.out.size=n at size
  obtain ⟨u,coll,_,_,_⟩ := Enum.collect_path s.out tb cp w (table.keep vw (by decide)) (by simpa [size] using order)
    ((vw _ (by decide)).trans hv.table) loc ((vw _ (by decide)).trans hv.base.mat.columns) (size ▸ (vw _ (by decide)).trans hv.slots)
    (local_literals (vw.mono (by decide : ({198} : Finset ℕ)⊆locals 199)) hv.base.literals)
  have collectC := Enum.collect_count s.out tb cp w (table.keep vw (by decide)) (by simpa [size] using order)
    ((vw _ (by decide)).trans hv.table) loc ((vw _ (by decide)).trans hv.base.mat.columns) (size ▸ (vw _ (by decide)).trans hv.slots)
    (local_literals (vw.mono (by decide : ({198} : Finset ℕ)⊆locals 199)) hv.base.literals)
  rw [size] at collectC
  change Executed.count Enum.collect w ≤ 6+(19+11*(r+1))*2^(r+1) at collectC
  have outC : Executed.count (Named.Stmt.atom op') v=1 := Executed.atom _ _ (by simp [op',mov,Named.Op.lower])
  change Executed.count (.seq (powerTwo rank capacity) (.seq prepare (.seq Slots.clear (.seq (block os) (.seq charge
    (.seq (block setOps) (.seq loop (.seq (Named.Stmt.atom op') (.seq Enum.collect .skip))))))))) a ≤ _
  rw [Executed.seq pow (prep.seq (clear.seq (init.seq (bill.seq (set.seq (go.seq (output.seq (coll.seq (Physical.skip _))))))))),
    Executed.seq prep (clear.seq (init.seq (bill.seq (set.seq (go.seq (output.seq (coll.seq (Physical.skip _)))))))),
    Executed.seq clear (init.seq (bill.seq (set.seq (go.seq (output.seq (coll.seq (Physical.skip _))))))),
    Executed.seq init (bill.seq (set.seq (go.seq (output.seq (coll.seq (Physical.skip _)))))),
    Executed.seq bill (set.seq (go.seq (output.seq (coll.seq (Physical.skip _))))),
    Executed.seq set (go.seq (output.seq (coll.seq (Physical.skip _)))),
    Executed.seq go (output.seq (coll.seq (Physical.skip _))),
    Executed.seq output (coll.seq (Physical.skip _)),Executed.seq coll (Physical.skip _),Executed.skip,
    Executed.block os e (by simp [os,mov,Named.Op.lower]),Executed.block setOps g (by simp [setOps,mov,Named.Op.lower]),
    powC,clearC,loopC,outC,reps_work]
  have meters := width_sixteenth B
  have control := control_eighth B
  have fin : finalCost r=7+(30+11*r)*2^(r+1) := rfl
  have shape : (19+11*(r+1))*2^(r+1)=(30+11*r)*2^(r+1) := by ring
  unfold loopEntry at repC
  unfold SlideOracleV2.initialScans
  change Executed.count repeatText k+_ ≤ _ at repC
  change 2*Executed.count prepare b ≤ _ at prepC
  change 5+5*(r+1)+(Executed.count prepare b+(5+9*2^(r+1)+(4+(Executed.count charge f+(2+(1+Executed.count repeatText k+
    (1+(Executed.count Enum.collect w+0)))))))) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

/-- `RepsFees` holds for every full-rank basis. -/
theorem repsFees_of_rank {m d} (B : Mat m d) (p : ℕ) (rk : FullColRank B) : RepsFees B p := by
  intro r more a input arenaA ops pk cash
  have rkC : FullColRank (subbasis B (r+1) more) := subbasis_fullRank rk (r+1) more
  have correct := rankFacets_correct (initCols (subbasis B (r+1) more)) (init_fullRank rkC)
  exact Layer.reps_count input arenaA ops pk cash rkC correct

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV

/-- Round 8: the fee half is closed. `BasicResources` follows from the
physical tail envelope alone. -/
theorem basicResources_of_tailEnvelope
    (tails : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p → TailEnvelope p B) : BasicResources :=
  basicResources_of_reps tails (fun p B ad _ => Rank.repsFees_of_rank _ _
    (FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent _ (lll_unit B)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
