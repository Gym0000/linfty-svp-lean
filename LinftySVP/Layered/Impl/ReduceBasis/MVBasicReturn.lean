import LinftySVP.Layered.Impl.ReduceBasis.MVMappedTransport

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)
set_option maxRecDepth 14000

theorem tail_result {m d} (B : Mat m d) (s : Run (Change d)) {c up fp desc n u}
    (room : Room c up fp m d) (input : Input B s c up fp desc n u) :
    ∃ v, Physical tail u v ∧ SameOutside (tailWrites fp m d) u v ∧
      Result (mappedSVP B s) fp (nested s) desc n v := by
  have hu := room.uHigh
  have ue := room.changeEnd
  obtain ⟨a,first,fa,selection⟩ := selected_path B s room input
  obtain ⟨b,bill,fb,charged⟩ := costs_path B s (by omega) hu selection
  obtain ⟨v,head,fv,out⟩ := transport_path B s hu ue charged
  have small : costRegs⊆tailWrites fp m d := (by decide : costRegs⊆Face.bankArea).trans Finset.subset_union_left
  let endPath := Physical.append (xs := [joinCost,measure]) (ys := [transport]) bill (head.seq (Physical.skip _))
  exact ⟨v,Physical.append (xs := pickParts) (ys := [joinCost,measure,transport]) first endPath,(fa.trans (fb.mono small)).trans fv,out⟩

theorem basicRoom (p m d : ℕ) (hp : 257<p) :
    let q := BasicPreparation.scratch p m d
    Room q (LLL.uBase q m d) (frame p m d) m d := by
  intro q
  have high : 257<q := by dsimp [q,BasicPreparation.scratch]; omega
  have lo : q+2*(m*d)≤LLL.uBase q m d := by
    simp only [LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,
      Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have hi : LLL.uBase q m d+2*(d*d)≤frame p m d := by
    change _≤LLL.limit q m d; simp only [LLL.limit,LLL.cacheBase,LLL.vBase]; omega
  exact ⟨high,by omega,by omega,hi⟩

private theorem basic_init {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) {u : Memory}
    (pre : BasicPreparation.Output (BasicPreparation.scratch p m d) B u) :
    let q := BasicPreparation.scratch p m d
    let v := evalBlock basicOps u
    Physical (block basicOps) u v ∧ SameOutside Face.bankArea u v ∧
      Input B (lll B) q (LLL.uBase q m d) (frame p m d) 0 0 v := by
  intro q v
  let D : Finset ℕ := {150,168,218,249,250}
  have fr : SameOutside D u v := evalBlock_frame (by simp [basicOps,D,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have room := basicRoom p m d hp
  have upper := room.uHigh
  have high := room.cHigh
  have ops : u 216=((lll B).localOps : ℤ) := pre.cash.1
  refine ⟨Physical.blockRun _ _ (by simp [basicOps,Named.Op.lower]),fr.mono (by decide),
    (fr _ (by decide)).trans pre.rows,(fr _ (by decide)).trans pre.dim,(fr _ (by decide)).trans pre.stride,
    (fr _ (by decide)).trans pre.base,?_,(fr _ (by decide)).trans pre.uPtr,
    (fr _ (by decide)).trans pre.widthB,pre.cash.keep fr (by decide) (by decide),?_,?_,?_,?_,?_⟩
  · simp [v,basicOps,frame,LLL.limit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pre.cache,pre.dim]
  · simp [v,basicOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ops,Run.work,LLL.calls_nil]
  · simp [v,basicOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · simp [v,basicOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · intro i; exact (fr _ (by simp [D]; change 257<q at high; omega)).trans (pre.transformed i)
  · intro i; exact (fr _ (by simp [D]; change 257<LLL.uBase q m d at upper; omega)).trans (pre.change i)

theorem basic_return {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) (u : Memory)
    (entry : Represents (facts (Rank.seed p B)) u) :
    ∃ v, Physical basicCode u v ∧ SameOutside (basicArea p m d).cells u v ∧
      SlideOracle.Borrow (basicArea p m d) d v ∧ SlideOracle.decode v d=basicMV B ∧
      v 218=((basicMV B).work : ℤ) ∧ v 217=((basicMV B).peak : ℤ) ∧ v 249=0 ∧ v 250=0 := by
  let q := BasicPreparation.scratch p m d
  let fp := frame p m d
  let area := basicArea p m d
  have rm := basicRoom p m d hp
  have cend : q+2*(m*d) ≤ fp := rm.basisEnd
  have top := planeEnd (preparedBase fp d) m d
  have high : fp ≤ preparedBase fp d := by simp [preparedBase,answerBase]; omega
  obtain ⟨budget,run⟩ := BasicPreparation.run p hp B
  obtain ⟨a,lll,fa,pre⟩ := Physical.exists_result budget (fun w fit => run w fit u entry)
  obtain ⟨init,fb,input⟩ := basic_init p hp B pre
  obtain ⟨v,body,fv,ret⟩ := tail_result B (C5.lll B) rm input
  obtain ⟨dst,ptr,pos,low,last,vec⟩ := ret.ptr
  have ans : SlideOracle.answer v d=(basicMV B).out := by
    funext i; simp [SlideOracle.answer,SlideOracle.answerPtr,ptr,show dst≠0 by omega,vec,basicMV]
  have decode : SlideOracle.decode v d=basicMV B := by
    have calls : (basicMV B).calls=[] := by simp only [basicMV,fields,LLL.calls_nil]
    have ops : v 216=((basicMV B).localOps : ℤ) := ret.ops
    have pk : v 217=((basicMV B).peak : ℤ) := ret.peak
    conv_rhs => rw [show basicMV B=⟨(basicMV B).out,(basicMV B).localOps,(basicMV B).calls,(basicMV B).peak⟩ from rfl]
    simp [SlideOracle.decode,ans,ConditionPort.queriesLen,ret.history.2,ledger,peak,ops,pk,calls]
  have aSub : (BasicPreparation.area p m d).cells⊆area.cells := by
    apply Finset.union_subset_union (by rfl)
    exact Finset.Ico_subset_Ico le_rfl (by change fp≤Rank.limit (preparedBase fp d) m d; omega)
  have bSub : tailWrites fp m d⊆area.cells := Finset.union_subset_union (by rfl)
    (Finset.Ico_subset_Ico (by change q≤fp; omega) le_rfl)
  dsimp [answerBase] at low
  exact ⟨v,lll.seq (init.seq body),((fa.mono aSub).trans (fb.mono Finset.subset_union_left)).trans (fv.mono bSub),
    Or.inr ⟨dst,ptr,pos,show q≤dst by omega,last.trans ((Nat.le_add_right ..).trans top)⟩,
    decode,ret.work,ret.peak,ret.history⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
