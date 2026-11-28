import LinftySVP.Layered.Impl.ReduceBasis.UniformSupport
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedTransport
import LinftySVP.Layered.Impl.Grid.Link

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedTransport
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Mapped

theorem destinationFragment (fp sp d : ℕ) :
    Fragment destCode destWrites (fun u => u 255=(fp : ℤ) ∧ u 146=(sp : ℤ) ∧ u 161=(d : ℤ))
      (fun u => u 166=(dest fp sp d : ℤ)) := by
  let P (u : Memory) := u 255=(fp : ℤ) ∧ u 146=(sp : ℤ) ∧ u 161=(d : ℤ)
  let Q (u : Memory) := u 166=(answerBase fp : ℤ) ∧ u 151=((answerBase fp+d : ℕ) : ℤ)-sp ∧ u 161=(d : ℤ)
  have start : Fragment (block destOps) destWrites P Q := by
    apply Fragment.uniformBlock (det := by simp [destOps,Named.Op.lower])
    · intro u v h g
      simp [destOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,h.1,h.2.1,h.2.2,g.1,g.2.1,g.2.2]
    · intro u h
      refine ⟨evalBlock_frame (by simp [destOps,destWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
      simp [Q,destOps,answerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2]
  have finish : Fragment (.ifPos 151 (block moveDest) .skip) destWrites Q (fun _ => True) := by
    by_cases on : 0<((answerBase fp+d : ℕ) : ℤ)-sp
    · apply Fragment.yes on (fun _ h => h.2.1)
      apply Fragment.uniformBlock (det := by simp [moveDest,Named.Op.lower])
      · intro u v h g
        simp [moveDest,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
          memoryAddresses,operands,Finsupp.update_apply,h.1,h.2.2,g.1,g.2.2]
      · intro u _
        exact ⟨evalBlock_frame (by simp [moveDest,destWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]),trivial⟩
    · exact Fragment.no on (fun _ h => h.2.1) (by decide) (fun _ _ => trivial)
        ((SlideSwitch.skip destWrites Q).weaken (fun _ => id) (fun _ _ => trivial))
  apply SlideMemory.sameResult (start.seq finish)
  intro u h; exact dest_path fp sp d u h.1 h.2.1 h.2.2

theorem headFragment (sp d : ℕ) :
    Fragment (block headOps) {163,165} (fun u => u 161=(d : ℤ) ∧ u 146=(sp : ℤ) ∧ u 44=0)
      (fun u => u 163=(d : ℤ) ∧ u 165=(sp : ℤ)) := by
  apply Fragment.uniformBlock (det := by simp [headOps,Named.Op.lower])
  · intro u v h g
    simp [headOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.1,h.2.1,h.2.2,g.1,g.2.1,g.2.2]
  · intro u h
    exact ⟨evalBlock_frame (by simp [headOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [headOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2]⟩

theorem publishFragment (dst ops kids : ℕ) :
    Fragment (block publishOps) {146,218}
      (fun u => u 166=(dst : ℤ) ∧ u 44=0 ∧ u 216=(ops : ℤ) ∧ u 251=(kids : ℤ)) (fun _ => True) := by
  apply Fragment.uniformBlock (det := by simp [publishOps,Named.Op.lower])
  · intro u v h g
    simp [publishOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2,g.1,g.2.1,g.2.2.1,g.2.2.2]
  · intro u _
    exact ⟨evalBlock_frame (by simp [publishOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),trivial⟩

/-- The original transport, including its alias-dependent destination and
null input, with one budget for every completion of a fixed borrowed pointer. -/
theorem fragment {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n sp : ℕ)
    (hu : 257<up) (sep : up+2*(d*d)≤fp) :
    Fragment transport (tailWrites fp m d)
      (fun u => Charged B s fp up desc n u ∧ u 146=(sp : ℤ))
      (Result (mappedSVP B s) fp (nested s) desc n) := by
  let z := (svpPrepared (applyChange B s.out)).out
  let dst := dest fp sp d
  obtain ⟨bd,rd⟩ := destinationFragment fp sp d
  obtain ⟨bi,ri⟩ := headFragment sp d
  obtain ⟨bh,rh⟩ := SlideHead.run s.out z up sp dst
  obtain ⟨bp,rp⟩ := publishFragment dst (mappedSVP B s).localOps (nested s)
  refine ⟨bd.join (bi.join (bh.join bp)),fun w fit u pre => ?_⟩
  simp only [Budget.fits_join] at fit
  obtain ⟨df,inf,hf,pf⟩ := fit
  let h := pre.1
  obtain ⟨sp',ptr,data⟩ := h.selected
  have eq : sp'=sp := by have := pre.2; omega
  subst sp'
  obtain ⟨lower,limit,apart⟩ := destination (fp := fp) (sp := sp) (d := d)
  change answerBase fp≤dst at lower
  change dst+d≤preparedBase fp d at limit
  change dst+d ≤ sp ∨ sp+d ≤ dst at apart
  have hd : 257<dst := by dsimp [answerBase] at lower; omega
  obtain ⟨a,i,go,ib,fa,atOut⟩ := rd w df u ⟨h.saved.origin,ptr,h.dim⟩
  obtain ⟨b,j,init,jb,fb,rank⟩ := ri w inf a
    ⟨(fa _ (by decide)).trans h.dim,(fa _ (by decide)).trans ptr,(fa _ (by decide)).trans h.lit.1⟩
  let D := destWrites ∪ ({163,165} : Finset ℕ)
  have ub : SameOutside D u b := (fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)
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
  obtain ⟨v,k,head,kb,fv,_⟩ := rh w hf b raw
  have headFree (i : ℕ) (hr : i=44 ∨ i=166 ∨ i=216 ∨ i=251) : i∉SlideHead.area dst d := by
    simp [SlideHead.area,SlideHead.rowCells,SlideHead.arithmeticCells,SlideCount.scratch,
      SlideHead.outer,SlideHead.inner,Port.reg,show ctl=256 from rfl]; omega
  have eq (i : ℕ) (hr : i=44 ∨ i=216 ∨ i=251) : v i=u i :=
    (fv _ (headFree _ (by tauto))).trans (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega))
  obtain ⟨e,l,last,lb,_,_⟩ := rp w pf v
    ⟨(fv _ (headFree _ (by simp))).trans ((fb _ (by decide)).trans atOut),
      (eq _ (by simp)).trans h.lit.1,(eq _ (by simp)).trans h.cash.1,(eq _ (by simp)).trans h.saved.children⟩
  have textEq : Grid.Link.Equiv (.seq destCode (.seq (block headOps) (.seq SlideHead.code (.seq (block publishOps) .skip)))) transport := by
    intro pc
    simp only [destCode,transport,seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,
      Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  have path := Grid.Link.steps textEq (go.seq (init.seq (head.seq (last.seq (Steps.skip w e)))))
  obtain ⟨e',phys,fr,result⟩ := transport_path B s hu sep h
  have equal : e=e' := phys.memory path
  subst e'
  exact ⟨e,_,path,by change i+(j+(k+(l+0))) ≤ bd.steps+(bi.steps+(bh.steps+bp.steps)); omega,fr,result⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedTransport
