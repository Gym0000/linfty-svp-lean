import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private def RecordInput (rp dst p m d work fee : ℕ) (u : Memory) :=
  Params u rp dst p m d ∧ u 218=(work : ℤ) ∧ u 216=(fee : ℤ)

private theorem writeOne (rp i n : ℕ) (r : R) (hi : r.val≠140 ∧ r.val≠143) :
    SlideSteps.Fragment (Layered.block (SlideRecord.field i r)) {140,143,rp+i}
      (fun u => u 3=(rp : ℤ) ∧ u r.val=(n : ℤ)) (fun v => v (rp+i)=(n : ℤ)) := by
  have loc : ((rp : ℤ)+i).toNat=rp+i := by omega
  apply Fragment.uniformBlock (det := by simp [SlideRecord.field,Named.Op.lower])
  · intro u v h g
    simp [SlideRecord.field,blockBudget,atomBudget,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h.1,g.1,h.2,g.2,hi.1,hi.2,loc]
  · intro u h
    exact ⟨evalBlock_frame (by simp [SlideRecord.field,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,loc]),
      by simp [SlideRecord.field,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,hi.1,hi.2,loc]⟩

theorem recordBudget (rp dst p m d work fee : ℕ) (hr : 257<rp) :
    Paid recordCode (recordCells rp) (fun u => Params u rp dst p m d ∧ u 218=(work : ℤ) ∧ u 216=(fee : ℤ))
      (fun _ => True) 20 := by
  let P := RecordInput rp dst p m d work fee
  let D := recordCells rp
  have writes (i : ℕ) (xs : List (R × ℕ)) (stop : i+xs.length ≤ 5)
      (read : ∀ r∈xs, r.1.val≠140 ∧ r.1.val≠143 ∧ ∀ u, P u → u r.1.val=(r.2 : ℤ)) :
      SlideSteps.Fragment (SlideRecord.code i (xs.map Prod.fst)) D P P := by
    induction xs generalizing i with
    | nil => exact SlideSwitch.skip _ _
    | cons a xs ih =>
      obtain ⟨lo,hi,val⟩ := read a (by simp)
      have f := (writeOne rp i a.2 a.1 ⟨lo,hi⟩).weaken (P' := P)
        (fun u h => ⟨h.1.desc,val u h⟩) (fun _ => id)
      have inc : ({140,143,rp+i} : Finset ℕ)⊆D := by
        intro j hj; simp [D,recordCells] at *; omega
      apply Fragment.seq (SlideCount.retain f inc ?_)
      · exact ih (i+1) (by simp at stop; omega) (fun a h => read a (by simp [h]))
      · intro u v h fr _
        have same (r : ℕ) (lt : r<257) (n₀ : r≠140) (n₁ : r≠143) : v r=u r := fr _ (by simp; omega)
        exact ⟨⟨(same 3 (by decide) (by decide) (by decide)).trans h.1.desc,
          (same 4 (by decide) (by decide) (by decide)).trans h.1.answer,
          (same 5 (by decide) (by decide) (by decide)).trans h.1.src,
          (same 6 (by decide) (by decide) (by decide)).trans h.1.rows,
          (same 7 (by decide) (by decide) (by decide)).trans h.1.rank⟩,
          (same 218 (by decide) (by decide) (by decide)).trans h.2.1,(same 216 (by decide) (by decide) (by decide)).trans h.2.2⟩
  let args : List (R × ℕ) := [(6,m),(7,d),(5,p),(4,dst),(218,work)]
  have first := writes 0 args (by simp [args]) (by
    intro x hx
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by norm_num,by norm_num,?_⟩
    exacts [fun u h => h.1.rows,fun u h => h.1.rank,fun u h => h.1.src,fun u h => h.1.answer,fun u h => h.2.1])
  have endStep : SlideSteps.Fragment (Layered.block finishOps) D P (fun _ => True) := by
    apply Fragment.uniformBlock (det := by simp [finishOps,Named.Op.lower])
    · intro u v h g; simp [finishOps,blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,
        operands,Finsupp.update_apply,h.1.desc,g.1.desc,h.1.answer,g.1.answer,h.2.1,g.2.1,h.2.2,g.2.2]
    · intro u h; exact ⟨evalBlock_frame (by simp [finishOps,D,recordCells,writesIn,Named.Op.lower,bank,Op.writeAddress]),trivial⟩
  exact SlideStraightCost.paid (first.seq endStep) (show SlideStraightCost.price recordCode=some 20 from rfl)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
