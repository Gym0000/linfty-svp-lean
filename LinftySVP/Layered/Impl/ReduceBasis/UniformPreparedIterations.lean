import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFragment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.FragmentIn
open Algorithm Structured Kit ArrayKernel MV SlideSteps

/-- A counted loop adds its real controller cost. All iterations execute
inside the same address and operand limits, including the terminal test. -/
theorem times (i k len : R) (body : Text) (n fee T X : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ)
    (ik : i.val ≠ k.val) (il : i.val ≠ len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val ∉ W) (fk : k.val ∉ W) (fo : 45 ∉ W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (cap : 257 ≤ T) (width : max 1 n.size ≤ X)
    (step : ∀ j : Fin n, FragmentIn body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1)
      (I (j.val+1)) ⟨fee,T,X⟩) :
    FragmentIn (MV.times i k len body) (cursors i k ∪ W)
      (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) (I n) ⟨SlideMeasure.cost n fee,T,X⟩ := by
  rintro w fit m ⟨initial,length,zeroM,oneM⟩
  have room : 256 < w.hi := cap.trans fit.1
  have wide : n.size ≤ (w.env 0).width := (le_max_right _ _).trans (width.trans fit.2)
  have oneWide : bits (1:ℤ) ≤ (w.env 0).width := (le_max_left 1 _).trans (width.trans fit.2)
  have word {j : ℕ} (le : j ≤ n) : bits (j : ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans wide
  have reg (q : R) : q.val < w.hi := q.isLt.trans room
  have zeroWide : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  let C := cursors i k
  let start : Ops := [.const i 0,mov k len]
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (Layered.block tick))
  have ctlC : ctl ∈ C := by simp [C,cursors]
  have free : 45 ∉ C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have distinct (q : R) : q.val ≠ ctl := by have := q.isLt; change _ ≠ 256; omega
  have run (rem j : ℕ) (sum : j+rem=n) (a : Memory) (inv : I j a)
      (ix : a i.val=(j : ℤ)) (left : a k.val=(rem : ℤ)) (one : a 45=1) :
      ∃ v l, Steps w loop a v l ∧ l ≤ 3+(5+fee)*rem ∧ SameOutside (C ∪ W) a v ∧ I n v := by
    induction rem generalizing j a with
    | zero =>
      obtain rfl : j=n := by omega
      have fr := (SameOutside.refl C a).update ctlC 1
      refine ⟨_,3,Steps.whileDone (by rw [left]; decide) room (left ▸ zeroWide),by simp,
        fr.mono Finset.subset_union_left,stable _ fr inv⟩
    | succ rem ih =>
      obtain ⟨jlt,lte⟩ : j<n ∧ rem+1 ≤ n := by omega
      have leftWidth := word lte
      obtain ⟨b,l,st,le,fr,out⟩ := step ⟨j,jlt⟩ w fit a
        ⟨inv,ix,by simpa only [show n-j=rem+1 by omega] using left,one⟩
      have bi := (fr _ fi).trans ix
      have bk := (fr _ fk).trans left
      have bo := (fr _ fo).trans one
      have tickSafe : safeBlock w tick b := by
        have ro : 45 < w.hi := by omega
        simp (disch := omega) [tick,inc,dec,MV.one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,
          Op.instruction,memoryAddresses,operands,Finsupp.update_apply,Ne.symm ik,show 45≠i.val by omega,
          bi,bk,bo,(reg i),reg k,ro,oneWide,show addressBits j ≤ (w.env 0).width from (word jlt.le),
          show bits ((rem : ℤ)+1) ≤ (w.env 0).width from leftWidth]
      let c := evalBlock tick b
      have tickFrame : SameOutside C b c := evalBlock_frame (by
        simp [C,tick,inc,dec,cursors,writesIn,Op.writeAddress,Named.Op.lower,bank])
      have after := tickFrame.update ctlC 1
      have ic : c i.val=((j+1 : ℕ) : ℤ) := by
        simp [c,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik,bi,bo]
      have kc : c k.val=(rem : ℤ) := by
        simp [c,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          Ne.symm ik,show 45≠i.val by omega,bk,bo]
      obtain ⟨v,h,tail,cost,gr,last⟩ := ih (j+1) (by omega) (c.update ctl 1) (stable _ after out)
        (by simpa [Finsupp.update_apply,distinct] using ic) (by simpa [Finsupp.update_apply,distinct] using kc)
        ((after 45 free).trans bo)
      refine ⟨v,_,Steps.whileMore (by rw [left]; positivity) room (left ▸ leftWidth)
        (st.seq (Steps.block tick tickSafe)) tail,?_,
        ((fr.mono Finset.subset_union_right).trans (after.mono Finset.subset_union_left)).trans gr,last⟩
      change l ≤ fee at le
      change 1+(l+2)+2+h ≤ 3+(5+fee)*(rem+1)
      rw [Nat.mul_succ]; omega
  have rs := reg len
  have ri := reg i
  have rk := reg k
  have safe : safeBlock w start m := by
    simp (disch := omega) [start,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,Ne.symm il,show 44≠i.val by omega,length,zeroM,rs,ri,rk,show 44 < w.hi by omega,zeroWide,
      show addressBits n ≤ (w.env 0).width from wide]
  let a := evalBlock start m
  have fr : SameOutside C m a := evalBlock_frame (by
    simp [C,start,mov,cursors,writesIn,Named.Op.lower,bank,Op.writeAddress])
  obtain ⟨v,j,path,feeB,wr,out⟩ := run n 0 (Nat.zero_add n) a (stable _ fr initial)
    (by simp [a,start,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik])
    (by simp [a,start,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      Ne.symm il,show 44≠i.val by omega,length,zeroM]) ((fr 45 free).trans oneM)
  exact ⟨v,_,(Steps.block start safe).seq path,by change 2+j ≤ 5+(5+fee)*n; omega,
    (fr.mono Finset.subset_union_left).trans wr,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.FragmentIn
