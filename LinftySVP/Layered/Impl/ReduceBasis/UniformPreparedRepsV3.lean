import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRepsInit
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRepsBill
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def RankStepBounds.Layers (F : RankStepBounds) : Prop :=
  ∀ {m d} (p : ℕ) (B : Mat m d) (i : Fin d), 257<p →
    let r := i.val
    let C := Rank.subbasis B (r+1) i.isLt
    let prev := Rank.prefixResult B r i.isLt.le
    let n := 2^(r+1)
    let sv := Rank.savedAt p m d
    let tb := Rank.workAt p m d
    let T := Rank.limit p m d
    ∀ w : Window, (⟨F.steps p B i,T,F.words B i+addressBits T+2⟩ : Budget).fits w →
      ∀ a, Layer.Frame C prev.out p (2*d) sv tb n a → Slots.At (Array.replicate n none : Table (r+1)) tb a →
        a Layer.index.val=0 → a Layer.remaining.val=(layerFuel C:ℤ) → a target.val=0 →
        Ledger a (prev.localOps+4*n+arithmeticFee (width C)) (max prev.peak (width C)) →
          ∃ u k, Steps w Layer.loop a u k ∧ k≤ F.steps p B i ∧ u target.val=0

noncomputable def RankStepBounds.ofLayers (F : RankStepBounds) : RankStepBounds where
  steps := fun {m d} p B i =>
    let q := i.val+1
    let n := 2^q
    let C := Rank.subbasis B q i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let bill := repsBillBudget n (width C) (layerFuel C) P.localOps P.peak
    ((5+5*q)+(prepareSteps C+(5+9*n)))+(bill.steps+(F.steps p B i+(2+SlideMeasure.cost n (UniformVEnumIn.stepFee q))))
  words := fun {m d} B i =>
    let q := i.val+1
    let C := Rank.subbasis B q i.isLt
    let P := Rank.prefixResult B i.val i.isLt.le
    let bill := repsBillBudget (2^q) (width C) (layerFuel C) P.localOps P.peak
    max (prepareWords C) (max bill.width (max (F.words B i) (UniformVEnumIn.collectWords (Layer.built C P.out).out)))

theorem repsOfLayers (F : RankStepBounds) (layers : F.Layers) : F.ofLayers.Representatives := by
  intro m d p B i hp r C P sv tb T w fit a base ptr targetA cash
  let q := r+1
  let n := 2^q
  let cp := Layer.scratch tb m q n
  let V := P.out
  let A := (Layer.built C V).out
  let bill := repsBillBudget n (width C) (layerFuel C) P.localOps P.peak
  let X := F.ofLayers.words B i+addressBits T+2
  have more : r<d := i.isLt
  have top : T≤ w.hi := fit.1
  have wx : X≤(w.env 0).width := fit.2
  have spec : X=max (prepareWords C) (max bill.width (max (F.words B i) (UniformVEnumIn.collectWords A)))+T.size+2 := rfl
  obtain ⟨aw,payW⟩ : T.size≤ X ∧ bill.width≤ X := by omega
  have lw : F.words B i+addressBits T+2≤ X := by change F.words B i+T.size+2≤_; omega
  have dataW : UniformVEnumIn.collectWords A≤ X := by omega
  obtain ⟨cap,hm,pitch,save,slots⟩ := rankRoom (m:=m) hp (by omega : 0<d)
  have pT : p≤ T := by change p+2*m*d≤ T at save; omega
  have lenV : V.length≤2*2^r := Rank.rank_size (Rank.subbasis B r more.le)
  have smaller := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) more.le)
  have vT : V.length≤ T := lenV.trans (smaller.trans slots)
  have extent : Layer.repsEnd tb m q n≤ T := (Rank.heap_bounds (p:=p) (m:=m) (nums:=0) more (Nat.zero_le _)).1
  have gram := (Layer.end_bounds tb m r n).1
  have gT : Gram.limit cp m q≤ T := gram.trans ((le_max_left ..).trans extent)
  have listEnd : cp+n*q≤ T := (le_max_right ..).trans extent
  obtain ⟨e,k,head,kf,he,empty,fuel,targetE,paid⟩ := repsInitRun C V P.localOps P.peak hm pitch pT save vT gT
    aw (by (change prepareWords C+T.size≤_; omega)) w top wx a base ptr targetA cash
  obtain ⟨b,j,billing,jf,hb,tableB,idx,remaining,targetB,cashB⟩ := repsBillRun he fuel targetE empty _ _ paid w
    (cap.trans top) (payW.trans wx)
  obtain ⟨v,l,loop,lf,targetV⟩ := layers p B i hp w ⟨top,lw.trans wx⟩ b hb tableB idx remaining targetB cashB
  obtain ⟨v',ref,_,hv,tab,size,_⟩ := Layer.loop_path hb (layerFuel C) 0 (Array.replicate n none) tableB (by simp [n,q]) _ _ idx remaining cashB
  obtain rfl : v=v' := ref.memory loop
  change A.size=n at size
  let movOut := mov Enum.output Layer.childArena
  let c := (movOut.lower bank 0).eval v false
  have ptrC : v 211=(cp:ℤ) := hv.child
  have z : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have addrW : addressBits cp≤(w.env 0).width := (Nat.size_le_size (by omega : cp≤ T)).trans (aw.trans wx)
  have step : safeOp w v (movOut.lower bank 0) := by
    simp [movOut,mov,zero,Enum.output,Layer.childArena,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ptrC,
      hv.base.literals.1,z,addrW] <;> omega
  have move := Steps.atom movOut (by simp [movOut,mov,Named.Op.lower]) step
  have vc : SameOutside {198} v c := (SameOutside.refl _ _).update (by decide : 198∈({198}:Finset ℕ)) _
  have loc : c Enum.output.val=(cp:ℤ) := by simp [c,movOut,mov,zero,Enum.output,Layer.childArena,Named.Op.lower,bank,
    Op.eval,Finsupp.update_apply,ptrC,hv.base.literals.1]
  have sep : tb+A.size*(q+1)≤ cp := by rw [size]; dsimp [cp,Layer.scratch]; omega
  have hi := base.data.tableHigh
  have cellW (x : Coeff q) (mem : x∈tableValues A) (j : Fin q) : bits (x j)≤ X :=
    (SlideMemory.digit_le_width x j).trans ((UniformVEnumIn.le_coeffWords mem).trans dataW)
  have collect := UniformVEnumIn.collectIn A tb cp T X sep hi cap (size ▸ listEnd) aw cellW
  obtain ⟨u,h,last,hf,cu,_⟩ := collect w ⟨top,wx⟩ c ⟨tab.keep vc (by decide),(vc _ (by decide)).trans hv.table,loc,
    (vc _ (by decide)).trans hv.base.mat.columns,size ▸ (vc _ (by decide)).trans hv.slots,
    local_literals (vc.mono (by decide : ({198}:Finset ℕ)⊆locals 199)) hv.base.literals⟩
  let tailParts := [Layer.loop,op movOut,Enum.collect]
  have rest := appendSteps (xs:=repsBillParts) (ys:=tailParts) billing (loop.seq (move.seq (last.seq (Steps.skip _ _))))
  have all := appendSteps (xs:=repsInitParts) (ys:=repsBillParts++tailParts) head rest
  have preserved := cu 165 (Finset.notMem_union.mpr ⟨by decide,by simp [MV.words]; omega⟩)
  refine ⟨_,_,all,?_,preserved.trans ((vc _ (by decide)).trans targetV)⟩
  change h≤1+(SlideMeasure.cost A.size (UniformVEnumIn.stepFee q)+0) at hf
  rw [size] at hf
  change j≤ bill.steps at jf
  change k≤(5+5*q)+(prepareSteps C+(5+9*n)) at kf
  change k+(j+(l+(1+(h+0))))≤((5+5*q)+(prepareSteps C+(5+9*n)))+(bill.steps+(F.steps p B i+(2+SlideMeasure.cost n (UniformVEnumIn.stepFee q))))
  omega

theorem endpointOfLayers (F : RankStepBounds) (layers : F.Layers) :
    UniformPreparedSpec.Endpoint (resourcesOfRepresentatives F.ofLayers) :=
  endpointOfRepresentatives _ (repsOfLayers F layers)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
