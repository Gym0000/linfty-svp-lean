import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicProviderV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideHeadPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5

/-- Both alias choices for the borrowed vector take at most eight setup
instructions. The two nested integer-product loops run on the chosen slice. -/
theorem transport_count {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (hu : 257<up) (sep : up+2*(d*d)≤fp) (h : Charged B s fp up desc n u) :
    Executed.count transport u ≤ 12+SlideHead.stepFee d := by
  let z := (svpPrepared (applyChange B s.out)).out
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
  obtain ⟨budget,run⟩ := SlideHead.paid s.out z up sp dst
  obtain ⟨v,k,head,paid,_,_⟩ := run budget.window budget.fits_window b raw
  obtain ⟨other,actual,_,_⟩ := Physical.exists_result
    (Classical.choose (SlideHead.run s.out z up sp dst))
    (fun w fit => Classical.choose_spec (SlideHead.run s.out z up sp dst) w fit b raw)
  obtain rfl : v=other := actual.memory head
  let early : List Text := [block destOps,.ifPos 151 (block moveDest) .skip]
  have prefixRun : Physical (seqs early) u a := go.congr_text (fun _ => by
    simp [early,destCode,seqs,lowered,Named.Stmt.lower,fragment,locations])
  have prepCost := Executed.straight_bound prefixRun (k := 7) (by rfl)
  have last := Physical.blockRun publishOps v (by simp [publishOps,Named.Op.lower])
  have publish := last.seq (Physical.skip _)
  have hg := actual.seq publish
  change Executed.count (seqs (early++[block headOps,SlideHead.code,block publishOps])) u ≤ _
  rw [Executed.append_count (ys := [block headOps,SlideHead.code,block publishOps]) prefixRun (init.seq hg)]
  change _+Executed.count (.seq (block headOps) (.seq SlideHead.code (.seq (block publishOps) .skip))) a ≤ _
  rw [Executed.seq init hg,Executed.seq actual publish,Executed.seq last (Physical.skip _),Executed.skip,
    Executed.block headOps a (by simp [headOps,Named.Op.lower]),Executed.of_steps head,
    Executed.block publishOps v (by simp [publishOps,Named.Op.lower])]
  change _+(2+(k+(2+0))) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- The two dense copies, the fixed basic and mapped headers, and coefficient
transport have a single source of funding. All numerical debits remain free. -/
theorem mapped_admin_credit {m d} (B : Mat m d) :
    2*(12+10*BasisCopy.size m d)+Mapped.basicOps.length+Mapped.saveOps.length+
      Mapped.rankOps.length+(12+SlideHead.stepFee d) ≤ extra B := by
  let W := width B+2
  have rows : m ≤ W := by dsimp [W,C5.width]; omega
  have cols : d ≤ W := by dsimp [W,C5.width]; omega
  have two : 3 ≤ W := by dsimp [W,C5.width]; omega
  have prod := Nat.mul_le_mul rows cols
  have sq := Nat.mul_le_mul cols cols
  have avail := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega : 0<W) (by decide : 4 ≤ 8))
  rw [extra_eq]
  change 2*(12+10*(2*(m*d)))+7+14+6+(12+(5+(14+18*d)*d)) ≤ 32*W^8
  apply le_trans _ avail
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le two
  rw [hw] at prod sq cols ⊢
  nlinarith only [prod,sq,cols,Nat.zero_le w,Nat.zero_le (w^3)]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
