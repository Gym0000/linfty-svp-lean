import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop
import LinftySVP.Layered.Impl.ReduceBasis.SlideRecordBudget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private theorem fillRecordWordP (w : Window) (rp i : ℕ) (x : ℤ) (r : R)
    (high : 256<w.hi) (slot : rp+i<w.hi) (free : r.val≠140 ∧ r.val≠143)
    (wide : bits x ≤ (w.env 0).width) :
    PFrag w (Layered.block (SlideRecord.field i r)) {140,143,rp+i}
      (fun u => u 3=(rp : ℤ) ∧ u r.val=x) (fun v => v (rp+i)=x) 3 := by
  intro u h
  have loc : ((rp : ℤ)+i).toNat=rp+i := by omega
  refine ⟨_,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [SlideRecord.field,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,h.1,h.2,free.1,free.2,loc]
    (repeat' apply And.intro) <;> first | exact wide | window_close
  · exact evalBlock_frame (by simp [SlideRecord.field,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,h.1,loc])
  · simp [SlideRecord.field,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,free.1,free.2,loc]

theorem fillQueryRecordP (w : Window) (rp dst p m d work fee : ℕ)
    (hr : 257<rp) (endR : rp+5 ≤ w.hi) (db : dst<w.hi) (pb : p<w.hi) (mb : m<w.hi) (rb : d<w.hi)
    (ww : bits (work : ℤ) ≤ (w.env 0).width) (wf : bits (fee : ℤ) ≤ (w.env 0).width) :
    PFrag w SlideQuery.recordCode (SlideQuery.recordCells rp)
      (fun u => SlideQuery.Params u rp dst p m d ∧ u 218=(work : ℤ) ∧ u 216=(fee : ℤ))
      (SlideQuery.Published rp dst p m d work fee) 20 := by
  let P (u : Memory) := SlideQuery.Params u rp dst p m d ∧ u 218=(work : ℤ) ∧ u 216=(fee : ℤ)
  let D := SlideQuery.recordCells rp
  have writes (i : ℕ) (xs : List (R × ℕ)) (stop : i+xs.length ≤ 5)
      (read : ∀ r∈xs, r.1.val≠140 ∧ r.1.val≠143 ∧ bits (r.2 : ℤ) ≤ (w.env 0).width ∧
        ∀ u, P u → u r.1.val=(r.2 : ℤ)) :
      PFrag w (SlideRecord.code i (xs.map Prod.fst)) D P P (3*xs.length) := by
    induction xs generalizing i with
    | nil => exact fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,h⟩
    | cons a xs ih =>
      obtain ⟨lo,hi,bitsA,val⟩ := read a (by simp)
      have first := (fillRecordWordP w rp i (a.2 : ℤ) a.1 (by omega) (by simp at stop; omega)
        ⟨lo,hi⟩ bitsA).weaken (P' := P) (Q' := P) (D' := D)
        (fun u h => ⟨h.1.desc,val u h⟩) (by
          intro u v h fr _
          have same (r : ℕ) (lt : r<257) (n₀ : r≠140) (n₁ : r≠143) : v r=u r := fr _ (by simp; omega)
          exact ⟨⟨(same 3 (by decide) (by decide) (by decide)).trans h.1.desc,
            (same 4 (by decide) (by decide) (by decide)).trans h.1.answer,
            (same 5 (by decide) (by decide) (by decide)).trans h.1.src,
            (same 6 (by decide) (by decide) (by decide)).trans h.1.rows,
            (same 7 (by decide) (by decide) (by decide)).trans h.1.rank⟩,
            (same 218 (by decide) (by decide) (by decide)).trans h.2.1,
            (same 216 (by decide) (by decide) (by decide)).trans h.2.2⟩)
        (by intro j hj; simp [D,SlideQuery.recordCells] at *; omega) le_rfl
      exact (first.seq (ih (i+1) (by simp at stop; omega) (fun a h => read a (by simp [h])))).fee
        (by simp; omega)
  let args : List (R × ℕ) := [(6,m),(7,d),(5,p),(4,dst),(218,work)]
  have first := writes 0 args (by simp [args]) (by
    intro x hx
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by norm_num,by norm_num,?_,?_⟩
    all_goals first
      | exact bitsBelow mb
      | exact bitsBelow rb
      | exact bitsBelow pb
      | exact bitsBelow db
      | exact ww
      | (intro u h; first | exact h.1.rows | exact h.1.rank | exact h.1.src | exact h.1.answer | exact h.2.1))
  have last : PFrag w (Layered.block SlideQuery.finishOps) D P (fun _ => True) 5 := by
    intro u h
    refine ⟨_,5,Steps.block _ ?_,le_rfl,?_,trivial⟩
    · simp [SlideQuery.finishOps,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,
        operands,Finsupp.update_apply,h.1.desc,h.1.answer,h.2.1,h.2.2]
      (repeat' apply And.intro) <;> first | exact ww | exact wf | window_close
    · exact evalBlock_frame (by simp [SlideQuery.finishOps,D,SlideQuery.recordCells,writesIn,Named.Op.lower,
        bank,Op.writeAddress])
  apply fillResultP ((first.seq last).fee (by simp [args]))
  intro u h
  exact SlideQuery.publish u hr h.1 h.2.1 h.2.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
