import LinftySVP.Layered.Impl.ReduceBasis.ShortPageHeadTerm
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMeters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideHead

private theorem headRowP {d k p zp dst} (w : Window) (U : Change d) (z : Coeff k)
    (room : HeadRoom w U z p zp dst) (i : Fin d) :
    Top.PFrag w row rowCells (fun m => Raw U z p zp dst m ∧ m 180=(i.val : ℤ))
      (fun v => v 142=U.mulVec (first z) i) (1+(2+(d*(12+6)+3))) := by
  let f (j : Fin d) := U i j * first z j
  let P (n : ℕ) (m : Memory) := Raw U z p zp dst m ∧ m 180=(i.val : ℤ) ∧ m 142=LLL.prefSum f n
  have cover : rowCells ⊆ area dst d := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hi : 256 < w.hi := by have := room.vector; have := room.pointer; omega
  have init : Top.PFrag w (Layered.block [.const 142 0]) rowCells
      (fun m => Raw U z p zp dst m ∧ m 180=(i.val : ℤ)) (P 0) 1 := by
    intro m h
    let os : Ops := [.const 142 0]
    have fr : SameOutside ({142} : Finset ℕ) m (evalBlock os m) :=
      evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have sub : ({142} : Finset ℕ)⊆rowCells := by decide
    refine ⟨_,1,Steps.block os (by simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]; window_close),
      le_rfl,fr.mono sub,h.1.keep (fr.mono (sub.trans cover)),(fr 180 (by decide)).trans h.2,?_⟩
    simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have loop := Kern.countPF w inner d rowCells term P 12 Finset.subset_union_right hi room.dim
    (fun _ _ h => h.1.rank) (by
      intro n a b fr h
      exact ⟨h.1.keep (fr.mono (Finset.subset_union_right.trans cover)),(fr 180 (by decide)).trans h.2.1,
        (fr 142 (by decide)).trans h.2.2⟩) (by
      intro j
      let h := headTermP w U z room i j (LLL.prefSum f j.val) (room.partialSum i j.val j.isLt.le)
      apply h.weaken (fun _ h => ⟨h.1.1,h.1.2.1,h.2.1,h.1.2.2⟩) _ Finset.subset_union_left le_rfl
      intro a b ha fr val
      refine ⟨⟨ha.1.1.keep (fr.mono (Finset.subset_union_left.trans cover)),(fr 180 (by decide)).trans ha.1.2.1,?_⟩,
        (fr 178 (by decide)).trans ha.2.1⟩
      rw [LLL.sum_step f j]; exact val)
  exact (init.seq loop).weaken (fun _ h => h) (fun _ _ _ _ h => by
    simpa only [LLL.sum_full,Matrix.mulVec,dotProduct,f] using h.2.2) (fun _ => id) le_rfl

theorem rawHeadP {d k p zp dst} (w : Window) (U : Change d) (z : Coeff k)
    (room : HeadRoom w U z p zp dst) :
    Top.PFrag w code (area dst d) (Raw U z p zp dst)
      (fun v => ∀ i : Fin d, v (dst+i.val)=U.mulVec (first z) i) (stepFee d) := by
  apply recoverPaid (SlideHead.paid U z p zp dst)
  let P (_ : ℕ) := Raw U z p zp dst
  have hi : 256 < w.hi := by have := room.vector; have := room.pointer; omega
  have ctr : SlideCount.scratch outer ⊆ area dst d :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have rowWithin : rowCells ⊆ area dst d := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  let fee := 1+(2+(d*(12+6)+3))
  have go := Kern.countPF w outer d (area dst d) (.seq row (Layered.block storeOps)) P (fee+2) ctr hi room.dim
    (fun _ _ h => h.rank) (fun _ _ _ fr h => h.keep (fr.mono ctr)) (by
      intro i
      let Q (v : Memory) := Raw U z p zp dst v ∧ v 180=(i.val : ℤ) ∧ v 142=U.mulVec (first z) i
      have r : Top.PFrag w row (area dst d) (fun u => P i u ∧ SlideCount.head outer d i u) Q fee :=
        (headRowP w U z room i).weaken (fun u h => ⟨h.1,h.2.1⟩)
          (fun u v h fr val => ⟨h.1.keep (fr.mono rowWithin),(fr 180 (by decide)).trans h.2.1,val⟩) rowWithin le_rfl
      apply r.seq
      intro u h
      have top := room.target
      have addr : ((dst : ℤ)+i.val).toNat=dst+i.val := by omega
      have data := room.partialSum i d le_rfl
      rw [LLL.sum_full] at data
      change bits (U.mulVec (first z) i) ≤ _ at data
      have fr : SameOutside ({145,dst+i.val} : Finset ℕ) u (evalBlock storeOps u) := evalBlock_frame (by
        simp [storeOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1.result,h.2.1,addr])
      have sub : ({145,dst+i.val} : Finset ℕ) ⊆ area dst d := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · simp [area]
        · obtain rfl := Finset.mem_singleton.mp ha
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [i.isLt]))
      refine ⟨_,2,Steps.block _ ?_,le_rfl,fr.mono sub,h.1.keep (fr.mono sub),?_⟩
      · simp [storeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,
          Finsupp.update_apply,h.1.result,h.2.1,h.2.2,addr]
        (repeat' apply And.intro) <;> first | exact data | window_close
      · have ph := h.1.destHigh
        exact (fr 180 (by simp; omega)).trans h.2.1)
  exact (InstallWindow.ofPFrag go).safety

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· short_head_reads l); (· intro i h; short_head_bounds l)))
theorem headLoadsP {m d k hist} (w : Window) (l : SlideShort.Layout m d k hist) (U : Change d) (z : Coeff k)
    (room : HeadRoom w U z l.up l.zp l.dst) (top : l.work < w.hi) :
    Top.PRule w (seqs SlideShort.headTexts) (SlideShort.headArea l) (SlideShort.headInputs l U z)
      [coeff l.dst (U.mulVec (first z))] (15+stepFee d) := by
  have raw : Top.PRule w code (area l.dst d)
      [reg 161 d,reg 163 k,reg 164 l.up,reg 165 l.zp,reg 166 l.dst,change l.up U,coeff l.zp z]
      [coeff l.dst (U.mulVec (first z))] (stepFee d) := by
    apply (rawHeadP w U z room).weaken _ (fun _ _ _ _ h => ⟨h,trivial⟩) (fun _ => id) le_rfl
    intro u hu
    obtain ⟨rank,len,up,zp,dst,Udata,zdata,_⟩ := hu
    have zpos := room.pointer
    refine ⟨(scalar_holds ..).mp rank,(scalar_holds ..).mp len,(scalar_holds ..).mp up,(scalar_holds ..).mp zp,
      (scalar_holds ..).mp dst,by short_layout l,Or.inr zpos,by short_layout l,?_,?_,?_,?_⟩
    · intro i j; simpa [SlideWire.changeGrid] using ((SlideWire.toPairs (SlideWire.changeGrid U) l.up u Udata) j i).num
    · intro i; rw [ite_eq_right (show l.zp≠0 by omega)]; exact zdata i
    · intro i j; simp only [Finset.mem_Ico]; short_layout l
    · intro i _; simp only [Finset.mem_Ico]; short_layout l
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(stepFee d+0)))))) ?_ (by omega)
  adv (Top.loadP w l.fp 1 d 161 l.high (by short_layout l) (by short_layout l))
  adv (Top.loadP w l.fp 5 k 163 l.high (by short_layout l) (by short_layout l))
  adv (Top.loadP w l.fp 18 l.up 164 l.high (by short_layout l) (by short_layout l))
  adv (Top.loadP w l.fp 21 l.zp 165 l.high (by short_layout l) (by short_layout l))
  adv (Top.loadP w l.fp 10 l.dst 166 l.high (by short_layout l) (by short_layout l))
  adv raw
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
