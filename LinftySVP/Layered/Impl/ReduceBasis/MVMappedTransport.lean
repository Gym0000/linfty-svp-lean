import LinftySVP.Layered.Impl.ReduceBasis.MVMappedCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5

def dest (fp sp d : ℕ) := let a := answerBase fp; if sp<a+d then a+d+d else a
def destCode : Text := .seq (block destOps) (.ifPos 151 (block moveDest) .skip)
def destWrites : Finset ℕ := {150,151,166,ctl}

theorem dest_path (fp sp d : ℕ) (u : Memory) (origin : u 255=(fp : ℤ)) (pointer : u 146=(sp : ℤ))
    (dim : u 161=(d : ℤ)) :
    ∃ v, Physical destCode u v ∧ SameOutside destWrites u v ∧ v 166=(dest fp sp d : ℤ) := by
  let a := evalBlock destOps u
  have boot := Physical.blockRun destOps u (by simp [destOps,Named.Op.lower])
  have fr : SameOutside destWrites u a := evalBlock_frame (by simp [destOps,destWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have addr : a 166=(answerBase fp : ℤ) ∧ a 151=((answerBase fp+d : ℕ) : ℤ)-sp := by
    simp [a,destOps,answerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,origin,pointer,dim]
  by_cases lt : sp<answerBase fp+d
  · have on : 0<a 151 := by rw [addr.2]; omega
    have shifted := Physical.blockRun moveDest a (by simp [moveDest,Named.Op.lower])
    have ff : SameOutside destWrites a (evalBlock moveDest a) := evalBlock_frame (by
      simp [moveDest,destWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨_,boot.seq (Physical.yes on shifted),fr.trans ff,?_⟩
    simp [moveDest,dest,lt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr.1,(fr 161 (by decide)).trans dim]
  · have off : ¬0<a 151 := by rw [addr.2]; omega
    refine ⟨_,boot.seq (Physical.no off (Physical.skip _)),fr.update (by decide) 1,?_⟩
    simpa [dest,lt,Finsupp.update_apply,show ctl=256 from rfl] using addr.1

structure Result {d} (q : Run (Coeff d)) (fp n desc count : ℕ) (v : Memory) : Prop where
  ptr : ∃ dst : ℕ, v 146=(dst : ℤ) ∧ 0<dst ∧ answerBase fp≤dst ∧ dst+d≤preparedBase fp d ∧
    ∀ i, v (dst+i.val)=q.out i
  ops : v 216=(q.localOps : ℤ)
  peak : v 217=(q.peak : ℤ)
  work : v 218=(q.work : ℤ)
  history : v 249=(desc : ℤ) ∧ v 250=(count : ℤ)
  children : v 251=(n : ℤ)

theorem transport_path {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (hu : 257<up) (sep : up+2*(d*d)≤fp) (h : Charged B s fp up desc n u) :
    ∃ v, Physical transport u v ∧ SameOutside (tailWrites fp m d) u v ∧ Result (mappedSVP B s) fp (nested s) desc n v := by
  let z := (svpPrepared (applyChange B s.out)).out
  let model := mappedSVP B s
  obtain ⟨sp,ptr,data⟩ := h.selected
  let dst := dest fp sp d
  obtain ⟨lower,limit,apart⟩ := destination (fp := fp) (sp := sp) (d := d)
  change answerBase fp≤dst at lower
  change dst+d≤preparedBase fp d at limit
  change dst+d ≤ sp ∨ sp+d ≤ dst at apart
  have hd : 257<dst := by dsimp [answerBase] at lower; omega
  obtain ⟨a,go,fa,atOut⟩ := dest_path fp sp d u h.saved.origin ptr h.dim
  let b := evalBlock headOps a
  have init := Physical.blockRun headOps a (by simp [headOps,Named.Op.lower])
  have fb : SameOutside ({163,165} : Finset ℕ) a b := evalBlock_frame (by
    simp [headOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let D := destWrites ∪ ({163,165} : Finset ℕ)
  have ub : SameOutside D u b := (fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)
  have lit := (fa 44 (by decide)).trans h.lit.1
  have pA := (fa 146 (by decide)).trans ptr
  have dA := (fa 161 (by decide)).trans h.dim
  have rank : b 163=(d : ℤ) ∧ b 165=(sp : ℤ) := by
    simp [b,headOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit,pA,dA]
  have raw : SlideHead.Raw s.out z up sp dst b := by
    refine ⟨(ub _ (by decide)).trans h.dim,rank.1,(ub _ (by decide)).trans h.matrix,rank.2,
      (fb _ (by decide)).trans atOut,hu,data.imp And.left And.left,hd,?_,?_,?_,?_⟩
    · intro i j
      exact (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega)).trans
        (by simpa [SlideWire.changeGrid] using (SlideWire.toPairs _ _ _ h.saved.change j i).num)
    · intro i
      rcases data with ⟨rfl,eq⟩|⟨pos,found⟩
      · simp [z,eq]
      · simp [show sp≠0 by omega]
        exact (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega)).trans (found i)
    · intro i j
      have ix : j.val*d+i.val<d*d := by
        have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at this; have := i.isLt; omega
      simp only [Finset.mem_Ico]; dsimp [answerBase] at lower; omega
    · intro i _; have := i.isLt; simp only [Finset.mem_Ico]; omega
  obtain ⟨budget,run⟩ := SlideHead.run s.out z up sp dst
  obtain ⟨v,head,fv,ans⟩ := Physical.exists_result budget (fun w fit => run w fit b raw)
  have headFree (i : ℕ) (hr : i=44 ∨ i=166 ∨ i=216 ∨ i=217 ∨ i=249 ∨ i=250 ∨ i=251) :
      i∉SlideHead.area dst d := by
    simp [SlideHead.area,SlideHead.rowCells,SlideHead.arithmeticCells,SlideCount.scratch,SlideHead.outer,SlideHead.inner,
      Port.reg,show ctl=256 from rfl]; omega
  have eq (i : ℕ) (hr : i=44 ∨ i=216 ∨ i=217 ∨ i=249 ∨ i=250 ∨ i=251) : v i=u i :=
    (fv _ (headFree _ (by tauto))).trans (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega))
  have vd := (fv _ (headFree 166 (by simp))).trans ((fb _ (by decide)).trans atOut)
  have vl := (eq 44 (by simp)).trans h.lit.1
  have ops : v 216=(model.localOps : ℤ) := (eq _ (by simp)).trans h.cash.1
  have kids := (eq _ (by simp)).trans h.saved.children
  let e := evalBlock publishOps v
  have finish := Physical.blockRun publishOps v (by simp [publishOps,Named.Op.lower])
  have fe : SameOutside ({146,218} : Finset ℕ) v e := evalBlock_frame (by
    simp [publishOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have code := Physical.append (xs := [block destOps,.ifPos 151 (block moveDest) .skip])
    (ys := [block headOps,SlideHead.code,block publishOps])
    (go.congr_text (fun _ => by simp [destCode,seqs,lowered,Named.Stmt.lower,fragment_seq,fragment,locations]))
    (init.seq (head.seq (finish.seq (Physical.skip _))))
  have output : s.out.mulVec (first z : Coeff d)=model.out := by
    have ez : (first z : Coeff d)=z := by funext i; simp [first,i.isLt]
    rw [ez]; exact (mapped_output B s).symm
  have cw : model.work=model.localOps+nested s := by simp only [model,fields,Run.work,nested]
  have sub {S : Finset ℕ} (small : S⊆Face.bankArea) : S⊆tailWrites fp m d := small.trans Finset.subset_union_left
  have high := (planeEnd (preparedBase fp d) m d).trans' (Nat.le_add_right ..)
  have within : SlideHead.area dst d⊆tailWrites fp m d := Finset.union_subset (Finset.union_subset
    (sub (by decide : SlideHead.rowCells∪SlideCount.scratch SlideHead.outer⊆Face.bankArea))
    ((Finset.Ico_subset_Ico (by dsimp [answerBase] at lower; omega) (by omega)).trans Finset.subset_union_right))
    (sub (by decide : ({145} : Finset ℕ)⊆Face.bankArea))
  refine ⟨e,code,((ub.mono (sub (by decide))).trans (fv.mono within)).trans (fe.mono (sub (by decide))),
    ⟨dst,?_,by omega,lower,limit,?_⟩,(fe _ (by decide)).trans ops,(fe _ (by decide)).trans ((eq _ (by simp)).trans h.cash.2),
    ?_,⟨(fe _ (by decide)).trans ((eq _ (by simp)).trans h.saved.descPtr),
      (fe _ (by decide)).trans ((eq _ (by simp)).trans h.saved.length)⟩,(fe _ (by decide)).trans kids⟩
  · simp [e,publishOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,vd,vl,dst]
  · intro i; exact (fe _ (by simp; omega)).trans ((ans i).trans (congrFun output i))
  · simp [e,publishOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ops,kids,cw,model]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
