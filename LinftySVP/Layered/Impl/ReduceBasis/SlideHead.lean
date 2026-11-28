import LinftySVP.Layered.Impl.ReduceBasis.SlideHeadTerm
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def row : Text := .seq (block [.const 142 0]) (inner.code term)
def storeOps : Ops := [.add 145 166 180,.store 145 142]
def code : Text := outer.code (.seq row (block storeOps))

private theorem rowPaid {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) (i : Fin d) :
    Paid row rowCells (fun m => Raw U z p zp dst m ∧ m 180=(i.val : ℤ))
      (fun v => v 142=U.mulVec (first z) i) (1+(5+(12+6)*d)) := by
  let f (j : Fin d) := U i j * first z j
  let P (n : ℕ) (m : Memory) := Raw U z p zp dst m ∧ m 180=(i.val : ℤ) ∧ m 142=LLL.prefSum f n
  have cover : rowCells⊆area dst d := ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have init : SlideSteps.Fragment (block [.const 142 0]) rowCells (fun m => Raw U z p zp dst m ∧ m 180=(i.val : ℤ)) (P 0) := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intros; rfl
    · intro m h
      have fr : SameOutside ({142} : Finset ℕ) m (evalBlock [.const 142 0] m) :=
        evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
      have sub : ({142} : Finset ℕ)⊆rowCells := by decide
      refine ⟨fr.mono sub,h.1.keep (fr.mono (sub.trans cover)),(fr 180 (by decide)).trans h.2,?_⟩
      simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have go := SlideCount.paid inner d 12 rowCells term P (by exact Finset.subset_union_right)
    (fun _ _ h => h.1.rank) (by
      intro n a b fr h
      exact ⟨h.1.keep (fr.mono (Finset.subset_union_right.trans cover)),(fr 180 (by decide)).trans h.2.1,
        (fr 142 (by decide)).trans h.2.2⟩) (by
      intro j
      let pre (m : Memory) := P j.val m ∧ SlideCount.head inner d j.val m
      have h := (termPath U z p zp dst i j (LLL.prefSum f j.val)).weaken
        (P' := pre) (fun _ h => ⟨h.1.1,h.1.2.1,h.2.1,h.1.2.2⟩) (fun _ h => h)
      apply SlideStraightCost.paid (n := 12) (ok := by rfl)
      apply SlideCount.retain h Finset.subset_union_left
      intro a b ha fr val
      refine ⟨⟨ha.1.1.keep (fr.mono (Finset.subset_union_left.trans cover)),
        (fr 180 (by decide)).trans ha.1.2.1,?_⟩,(fr 178 (by decide)).trans ha.2.1⟩
      rw [LLL.sum_step f j]; exact val)
  apply ((Paid.block init (by simp [Named.Op.lower])).seq go).widen (fun _ h => h) _ le_rfl
  intro v h
  simpa only [LLL.sum_full,Matrix.mulVec,dotProduct,f] using h.2.2

/-- Both counted loops and all indexed loads and stores of the final short vector. -/
theorem paidCore {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) :
    Paid code (area dst d) (Raw U z p zp dst)
      (fun v => ∀ i : Fin d, v (dst+i.val)=U.mulVec (first z) i) (5+(14+18*d)*d) := by
  let ans := U.mulVec (first z)
  let P (n : ℕ) (m : Memory) := Raw U z p zp dst m ∧ ∀ j : Fin d, j.val<n → m (dst+j.val)=ans j
  have ctr : SlideCount.scratch outer⊆area dst d :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have rowWithin : rowCells⊆area dst d :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have above (i : Fin d) (n : ℕ) (high : 257<dst) : dst+i.val∉rowCells ∧ dst+i.val∉SlideCount.scratch outer := by
    simp [rowCells,arithmeticCells,SlideCount.scratch,outer,inner,Port.reg,show ctl=256 from rfl]; omega
  let c := 1+(5+(12+6)*d)
  have go := SlideCount.paid outer d (c+2) (area dst d) (.seq row (block storeOps)) P ctr
    (fun _ _ h => h.1.rank) (by
      intro n a b fr h
      exact ⟨h.1.keep (fr.mono ctr),fun j lt => (fr _ (above j n h.1.destHigh).2).trans (h.2 j lt)⟩) (by
      intro i
      let Q (u : Memory) := P i.val u ∧ u 180=(i.val : ℤ) ∧ u 142=ans i
      let pre (m : Memory) := P i.val m ∧ SlideCount.head outer d i.val m
      have rowP := (rowPaid U z p zp dst i).widen
        (P' := pre) (fun _ h => ⟨h.1.1,h.2.1⟩) (fun _ h => h) le_rfl
      have got : Paid row (area dst d) pre Q c := by
        apply rowP.keep rowWithin (fun _ h => h)
        intro a b h fr val
        exact ⟨⟨h.1.1.keep (fr.mono rowWithin),fun j lt => (fr _ (above j i.val h.1.1.destHigh).1).trans (h.1.2 j lt)⟩,
          (fr 180 (by decide)).trans h.2.1,val⟩
      apply got.seq
      apply Paid.block (det := by simp [storeOps,Named.Op.lower])
      apply Fragment.uniformBlock (det := by simp [storeOps,Named.Op.lower])
      · intro a b h g
        simp [storeOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,h.1.1.result,g.1.1.result,h.2.1,g.2.1,h.2.2,g.2.2]
      · intro a h
        have loc : ((dst : ℤ)+i.val).toNat=dst+i.val := by omega
        let D : Finset ℕ := {145,dst+i.val}
        have fr : SameOutside D a (evalBlock storeOps a) := by
          apply evalBlock_frame
          simp [D,storeOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1.1.result,h.2.1,loc]
        have sub : D⊆area dst d := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|h₁
          · exact Finset.mem_union_right _ (by simp)
          · obtain rfl : j=dst+i.val := Finset.mem_singleton.mp h₁
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [i.isLt]))
        have high := h.1.1.destHigh
        refine ⟨fr.mono sub,⟨h.1.1.keep (fr.mono sub),?_⟩,(fr 180 (by simp [D]; omega)).trans h.2.1⟩
        intro j bound
        by_cases eq : j=i
        · subst j; simp [storeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1.result,h.2.1,h.2.2,loc]
        · have ne : j.val≠i.val := fun e => eq (Fin.ext e)
          exact (fr _ (by simp [D,ne]; omega)).trans (h.1.2 j (by omega)))
  exact go.widen (fun _ h => ⟨h,by simp⟩) (fun _ h i => h.2 i i.isLt) (by dsimp [c]; nlinarith)

theorem run {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) :
    SlideSteps.Fragment code (area dst d) (Raw U z p zp dst)
      (fun v => ∀ i : Fin d, v (dst+i.val)=U.mulVec (first z) i) := (paidCore U z p zp dst).fragment

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
