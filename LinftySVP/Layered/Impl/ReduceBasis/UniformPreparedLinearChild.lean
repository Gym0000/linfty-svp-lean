import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWords
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerNextV3

/-! The child target, bounded enumeration, caller restoration, insert list and layer tick. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def enumCallRuns₂ {m r} (C : Mat m r) (t : Point m) (V : List (Coeff r)) (p s tp vp cp ops pk T : ℕ) : Prop :=
  ∀ w : Window, T≤w.hi → UniformVEnumIn.enumWords₂ C t V ops pk+addressBits T+2≤(w.env 0).width →
    ∀ e, UniformVEnumIn.enumPre C t V p s tp vp cp ops pk e → ∃ f k, Steps w Enum.body e f k

noncomputable def childWords₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i ops pk : ℕ) :=
  max (childStartWords B i) (max (UniformVEnumIn.enumWords₂ (initCols B) (Layer.targetValue B i) V ops pk) (width B).size)

theorem childOfEnumRuns₂ {m r outer p vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (i ops pk : ℕ)
    (old : UniformPreparedChild.EnumUniform) (pitch : 2*outer≤T) (dimT : r+1≤T)
    (extent : Enum.past (Layer.scratch tb m (r+1) n) m r≤T) (aw : T.size≤X)
    (allow : childWords₂ B V i ops pk+addressBits T+2≤X)
    (runs : enumCallRuns₂ (initCols B) (Layer.targetValue B i) V p (2*outer) (Layer.pointAt tb (r+1) n)
      vp (Layer.scratch tb m (r+1) n) ops pk T)
    (w : Window) (top : T≤w.hi) (wide : X≤(w.env 0).width) (a : Memory) (frame : Layer.Frame B V p (2*outer) vp tb n a)
    (idx : a Layer.index.val=(i:ℤ)) (cash : Ledger a ops pk) :
    ∃ u k, Steps w (seqs Layer.childParts) a u k ∧ k≤childSteps B V p (2*outer) vp tb n i ops pk ∧ u target.val=0 := by
  let pt := Layer.pointAt tb (r+1) n
  let cp := Layer.scratch tb m (r+1) n
  let C := initCols B
  let t := Layer.targetValue B i
  let list := (enumerate C V t).out
  let dst := Enum.valuesBase cp m r (2^r)
  have tableEnd : dst+2^r*r≤T := extent
  have cpAddr : cp≤dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
  have cpT : cp≤T := by omega
  have startT : tb+n*((r+1)+1)+(r+1)+2*m≤T := cpT
  have th := frame.base.data.tableHigh
  have wEq : max (childStartWords B i) (max (UniformVEnumIn.enumWords₂ C t V ops pk) (width B).size)+T.size+2≤X := allow
  have eW : UniformVEnumIn.enumWords₂ C t V ops pk+addressBits T+2≤X := by change _+T.size+2≤_; omega
  obtain ⟨e,j,front,jf,lay,pre,ptb,capacity,outerW⟩ := childStartRun B V i ops pk pitch dimT cpT aw
    (by omega) w top wide a frame idx cash
  obtain ⟨D,en⟩ := enumAtPitchOfRuns old C t V outer p pt vp cp ops pk T _ lay runs
  obtain ⟨f,k,call,kf,_⟩ := en w ⟨top,eW.trans wide⟩ e pre
  obtain ⟨f',ref,ef,loc,num,_,_⟩ := Enum.body_path pre.1 lay pre.2.1 _ _ pre.2.2
  obtain rfl : f=f' := ref.memory call
  have cpHigh : 257<cp := by dsimp [cp,Layer.scratch]; omega
  have free (z : R) (ok : z.val∉Enum.bodyRegs) := ef z.val (by
    have := z.isLt; simp [Enum.bodyWrites,ok]; omega)
  have rk : f 161=(r:ℤ) := (free rank (by decide)).trans pre.1.matrix.columns
  have dp : f 198=(dst:ℤ) := loc
  have len : f 199=(list.length:ℤ) := num
  have zf : f 44=0 := (free 44 (by decide)).trans pre.1.literals.1
  have of' : f 45=1 := (free 45 (by decide)).trans pre.1.literals.2.1
  have rd (k : ℕ) (hk : k≤T) : addressBits k≤(w.env 0).width := (Nat.size_le_size hk).trans (aw.trans wide)
  have oneW : bits (1:ℤ)≤(w.env 0).width := rd 1 (by omega)
  have zeroW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have Z : 2^r≤T := by
    have bound : cp+2*r+2*m+2^r*(r+1)≤dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
    have po : 2^r≤2^r*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have small : list.length≤T := (enumListLength C t V).trans Z
  let back : Ops := [mov Layer.list Enum.output,mov Layer.number Enum.length,inc rank]
  let g := evalBlock back f
  have ok : safeBlock w back f := by
    simp [back,Layer.list,Layer.number,Enum.output,Enum.length,rank,mov,inc,zero,one,safeBlock,safeOp,
      Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,dp,len,rk,zf,of',
      rd dst (by omega),rd _ small,rd r (by omega),oneW,zeroW] <;> omega
  have fg : SameOutside ({161,214,215}:Finset ℕ) f g := evalBlock_frame (by
    simp [back,Layer.list,Layer.number,Enum.output,Enum.length,rank,mov,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have gp : g 208=(tb:ℤ) := (fg 208 (by decide)).trans ((free Layer.parentTable (by decide)).trans ptb)
  have gc : g 207=(n:ℤ) := (fg 207 (by decide)).trans ((free Layer.capacity (by decide)).trans capacity)
  have gw : g 206=(width B:ℤ) := (fg 206 (by decide)).trans ((free Layer.outerWidth (by decide)).trans outerW)
  have zz : g 44=0 := (fg 44 (by decide)).trans zf
  have nT : n≤T := (Nat.le_mul_of_pos_right n (by omega : 0<(r+1)+1)).trans (by omega)
  let select : Ops := [mov table Layer.parentTable,mov slots Layer.capacity,mov wb Layer.outerWidth,.const target 0]
  have last : safeBlock w select g := by
    have mw : addressBits (width B)≤(w.env 0).width := (by omega : (width B).size≤X).trans wide
    simp [select,mov,zero,table,slots,wb,target,Layer.parentTable,Layer.capacity,Layer.outerWidth,safeBlock,safeOp,
      Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,gp,gc,gw,zz,rd _ nT,
      rd tb (by omega),mw,zeroW] <;> omega
  let finish := call.seq ((Steps.block back ok).seq ((Steps.block select last).seq (Steps.skip _ _)))
  have all := appendSteps (xs:=childStartParts) (ys:=[Enum.body,block back,Layer.selectOuter]) front finish
  refine ⟨_,_,all,?_,?_⟩
  · change k≤UniformVEnumIn.enumSteps C t V p (2*outer) pt vp cp ops pk at kf
    change j+(k+(3+(4+0)))≤childStartSteps B i+(UniformVEnumIn.enumSteps C t V p (2*outer) pt vp cp ops pk+7)
    omega
  · simp [select,target,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

noncomputable def layerNextWords₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i k : ℕ) (A : Table (r+1)) (ops pk : ℕ) :=
  let en := Layer.neighborResult B V i
  let ins := Layer.inserted B V i A
  max (childWords₂ B V i ops pk) (max (insertWords B A i (ops+en.localOps) (max pk en.peak) en.out)
    (tickWords i k (ops+en.localOps+ins.localOps)))

theorem layerNextOfEnumRuns₂ {m r outer p vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (i k : ℕ) (A : Table (r+1)) (ops pk : ℕ)
    (old : UniformPreparedChild.EnumUniform) (pitch : 2*outer≤ T) (dimT : r+1≤ T)
    (extent : Enum.past (Layer.scratch tb m (r+1) n) m r≤ T) (aw : T.size≤ X) (allow : layerNextWords₂ B V i k A ops pk+addressBits T+2≤ X)
    (runs : enumCallRuns₂ (initCols B) (Layer.targetValue B i) V p (2*outer) (Layer.pointAt tb (r+1) n) vp (Layer.scratch tb m (r+1) n) ops pk T)
    (w : Window) (top : T≤ w.hi) (wide : X≤(w.env 0).width) (a : Memory) (h : Layer.Frame B V p (2*outer) vp tb n a)
    (tab : Slots.At A tb a) (cap : A.size=n) (idx : a Layer.index.val=(i:ℤ)) (left : a Layer.remaining.val=((k+1:ℕ):ℤ)) (cash : Ledger a ops pk) :
    ∃ u j, Steps w Layer.next a u j ∧ j≤ layerNextSteps B V p (2*outer) vp tb n i A ops pk ∧ u target.val=0 := by
  let en := Layer.neighborResult B V i
  let ins := Layer.inserted B V i A
  let pt := Layer.pointAt tb (r+1) n
  let cp := Layer.scratch tb m (r+1) n
  let dst := Enum.valuesBase cp m r (2^r)
  have th := h.base.data.tableHigh
  have start : tb+n*((r+1)+1)≤ pt := by dsimp [pt,Layer.pointAt,Layer.joinedAt]; omega
  have endAt : pt+2*m=cp := rfl
  have cpD : cp≤ dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
  have room : max (childWords₂ B V i ops pk) (max (insertWords B A i (ops+en.localOps) (max pk en.peak) en.out)
      (tickWords i k (ops+en.localOps+ins.localOps)))+T.size+2≤ X := allow
  have childW : childWords₂ B V i ops pk+addressBits T+2≤ X := by change _+T.size+2≤_; omega
  obtain ⟨b,j,child,jf,targetB⟩ := childOfEnumRuns₂ B V i ops pk old pitch dimT extent aw childW runs w top wide a h idx cash
  obtain ⟨b',ref,ab,hb,out,len,packed,paid⟩ := Layer.child_path h i idx ops pk cash
  obtain rfl : b=b' := ref.memory child
  have reg (q : R) (ok : q.val∉Layer.childRegs) := ab q.val (by have := q.isLt; simp [Layer.childHeap,ok]; omega)
  have tabB := tab.untouched ab (by
    intro j hj; have mem := Finset.mem_Ico.mp hj; rw [cap] at mem
    have bank : j∉Layer.childRegs := fun hit => by have := (show Layer.childRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea] at this; omega
    apply Finset.notMem_union.mpr; refine ⟨bank,fun hit => ?_⟩
    have low := (Finset.mem_Ico.mp hit).1; change pt≤ j at low; omega)
  have count := enumListLength (initCols B) (Layer.targetValue B i) V
  have cover : dst+en.out.length*r≤ T := (Nat.add_le_add_left (Nat.mul_le_mul_right r count) dst).trans (extent)
  have costI : insertWords B A i (ops+en.localOps) (max pk en.peak) en.out+addressBits T≤ X := by change _+T.size≤_; omega
  obtain ⟨e,l,fold,lf,be,_,_,meter⟩ := insertListV3 B V p (2*outer) vp tb n A i (ops+en.localOps) (max pk en.peak)
    dst en.out cap (by change pt≤ dst; omega) T (by omega) (by omega) dimT pitch cover w ⟨top,costI.trans wide⟩ b
    ⟨hb,tabB,packed,out,len,(reg Layer.index (by decide)).trans idx,paid⟩
  have kept (z : R) (fresh : z.val∉Layer.foldRegs) := be z.val (by have := z.isLt; simp [Layer.foldWrites,Layer.parentWords,fresh]; omega)
  obtain ⟨u,l',tick,limit,last⟩ := layerTick (a:=e) (w:=w) i k (ops+en.localOps+ins.localOps) (by omega)
    ((by omega : tickWords i k (ops+en.localOps+ins.localOps)≤ X).trans wide)
    ((kept Layer.index (by decide)).trans ((reg Layer.index (by decide)).trans idx))
    ((kept Layer.remaining (by decide)).trans ((reg Layer.remaining (by decide)).trans left))
    meter.1 ((kept 45 (by decide)).trans hb.base.literals.2.1) ((kept target (by decide)).trans targetB)
  let all := appendSteps (xs:=Layer.childParts) (ys:=Layer.insertList::tickParts) child (fold.seq tick)
  refine ⟨_,_,all,?_,last⟩
  change l≤ insertSteps B A i (ops+en.localOps) (max pk en.peak) en.out at lf
  change j+(l+l')≤ childSteps B V p (2*outer) vp tb n i ops pk+(insertSteps B A i (ops+en.localOps) (max pk en.peak) en.out+6)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
