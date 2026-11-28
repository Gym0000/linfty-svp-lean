import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankLoopV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerPrepareV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def RankStepBounds.Representatives (F : RankStepBounds) : Prop :=
  ∀ {m d} (p : ℕ) (B : Mat m d) (i : Fin d), 257<p →
    let r := i.val
    let C := Rank.subbasis B (r+1) i.isLt
    let prev := Rank.prefixResult B r i.isLt.le
    let sv := Rank.savedAt p m d
    let tb := Rank.workAt p m d
    let T := Rank.limit p m d
    ∀ w : Window, (⟨F.steps p B i,T,F.words B i+addressBits T+2⟩ : Budget).fits w →
      ∀ a, Layer.Base C prev.out p (2*d) sv tb a → a arena.val=(tb:ℤ) → a target.val=0 →
        Ledger a prev.localOps prev.peak → ∃ u k, Steps w Layer.representatives a u k ∧ k≤F.steps p B i ∧ u target.val=0

theorem rankLayerRun {m d p : ℕ} (F : RankStepBounds) (valid : F.Representatives) (B : Mat m d) (i : Fin d) (hp : 257<p)
    (win : Window) (fit : (⟨0,Rank.limit p m d,F.words B i+addressBits (Rank.limit p m d)+2⟩ : Budget).fits win)
    (v : Memory) (entry : @RankStepBounds.entry m d B p i.val i.isLt.le v) :
    ∃ e k, Steps win (seqs (Rank.beginParts++[block Rank.filterSetup])) v e k ∧ k≤6+F.steps p B i ∧ e target.val=0 := by
  let r := i.val
  have more : r<d := i.isLt
  let C := Rank.subbasis B (r+1) more
  let V := (Rank.prefixResult B r more.le).out
  let L := C5.representatives C V
  let sv := Rank.savedAt p m d
  let w := Rank.workAt p m d
  let cp := Layer.scratch w m (r+1) (2^(r+1))
  let T := Rank.limit p m d
  obtain ⟨h,targetV,cash⟩ := entry
  obtain ⟨cap,hm,pitch,_,slots⟩ := rankRoom (m:=m) hp (by omega : 0<d)
  have wt : w≤T := Rank.work_le_limit ..
  have top := cap.trans fit.1
  have words : F.words B i+addressBits T+2≤(win.env 0).width := fit.2
  have rd (x : ℕ) (hx : x≤T) : addressBits x≤(win.env 0).width :=
    (Nat.size_le_size hx).trans (by change addressBits T≤_; omega)
  have hh : 257<sv := by dsimp [sv,Rank.savedAt]; omega
  have early : sv≤w := Nat.le_add_right ..
  have oldSize : V.length*r≤2*2^d*d := by
    have len : V.length≤2*2^r := Rank.rank_size (Rank.subbasis B r more.le)
    exact Nat.mul_le_mul (len.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) more.le))) more.le
  let os : Ops := [inc rank,mov arena Rank.work]
  let a := evalBlock os v
  have num : v 161=(r:ℤ) := h.rank
  have area : v 242=(w:ℤ) := h.arena
  have zW : bits (0:ℤ)≤(win.env 0).width := Nat.zero_le _
  have oneW : bits (1:ℤ)≤(win.env 0).width := rd 1 (by omega)
  have first : safeBlock win os v := by
    simp [os,inc,mov,rank,arena,Rank.work,one,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,num,area,h.lit.1,h.lit.2.1,zW,oneW,rd w wt,rd r (by omega)] <;> omega
  have va : SameOutside ({161,168}:Finset ℕ) v a := evalBlock_frame (by
    simp [os,rank,arena,inc,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have now : a rank.val=((r+1:ℕ):ℤ) ∧ a arena.val=(w:ℤ) := by
    simp [a,os,rank,arena,Rank.work,inc,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,num,area,h.lit.1,h.lit.2.1]
  have raw := h.raw.keep (va.mono ((show ({161,168}:Finset ℕ)⊆Rank.stepRegs by decide).trans Finset.subset_union_left))
  have mat : BasisAt C p (2*d) a := ⟨(va _ (by decide)).trans h.rows,now.1,(va _ (by decide)).trans h.basis,
    (va _ (by decide)).trans h.stride,hp,fun a b => raw.cells a ⟨b.val,b.isLt.trans_le more⟩⟩
  have before (a : Fin m) (b : Fin (r+1)) : p+a.val*(2*d)+2*b.val+1<sv := Rank.matrix_before p a (⟨b.val,b.isLt.trans_le more⟩:Fin d)
  have input : Layer.Base C V p (2*d) sv w a := ⟨⟨hp,hh,hh.trans_le early,fun i j => (before i j).trans_le early,
    by dsimp [w,Rank.workAt,sv]; omega,mat.cell,h.packed.keep va (by intro k hit; have := (Finset.mem_Ico.mp hit).1; change sv≤k at this; simp; omega)⟩,
    mat,(va _ (by decide)).trans h.facets,(va _ (by decide)).trans h.count,local_literals (va.mono (by decide : ({161,168}:Finset ℕ)⊆locals 169)) h.lit⟩
  have paid := cash.keep va (by decide) (by decide)
  obtain ⟨b,k,reps,fee,tb⟩ := valid p B i hp win fit a input now.2 ((va _ (by decide)).trans targetV) paid
  obtain ⟨b',ref,_,resultPtr,len,_,_,matB,litB,_⟩ := Layer.reps_path input now.2 _ _ paid
  obtain rfl : b=b' := ref.memory reps
  have addr : b 198=(cp:ℤ) := resultPtr
  have ct : b 199=(L.out.length:ℤ) := len
  have dim : b 161=((r+1:ℕ):ℤ) := matB.columns
  let head := cp+L.out.length*(r+1)
  have lastBound : Filter.endAt head (r+1) (2*L.out.length)≤T := (Rank.heap_bounds more (Rank.representatives_size C V)).2
  have total : cp+L.out.length*(r+1)≤T := (show head≤Filter.endAt head (r+1) (2*L.out.length) by
    dsimp [Filter.endAt,Filter.afterKeys,Filter.auxAt,Filter.keysAt,Filter.deltaAt]; omega).trans lastBound
  have lenT : L.out.length≤T := (Nat.le_mul_of_pos_right _ (by omega : 0<r+1)).trans ((Nat.le_add_left _ cp).trans total)
  have mulW : bits ((L.out.length:ℤ)*((r:ℤ)+1))≤(win.env 0).width := by
    have h : bits (((L.out.length*(r+1):ℕ):ℤ))≤(win.env 0).width := rd _ (by omega)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  have rankW : bits ((r:ℤ)+1)≤(win.env 0).width := by
    have h : bits (((r+1:ℕ):ℤ))≤(win.env 0).width := rd _ (by omega)
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have setup : safeBlock win Rank.filterSetup b := by
    simp [Rank.filterSetup,facets,count,arena,aux,Enum.output,Enum.length,rank,mov,zero,safeBlock,safeOp,
      Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,addr,ct,dim,litB.1,
      rd cp (by omega),rd _ lenT,mulW,rankW,zW] <;> omega
  have done := appendSteps (xs:=Rank.beginParts) (ys:=[block Rank.filterSetup])
    ((Steps.block os first).seq (reps.seq (Steps.skip _ _))) ((Steps.block Rank.filterSetup setup).seq (Steps.skip _ _))
  have be : SameOutside ({49,166,167,168}:Finset ℕ) b (evalBlock Rank.filterSetup b) := evalBlock_frame (by
    simp [Rank.filterSetup,facets,count,arena,aux,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  exact ⟨_,_,done,by change 2+(k+0)+(4+0)≤6+_; omega,(be 165 (by decide)).trans tb⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
