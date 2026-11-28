import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeterFrames

/-! Arithmetic debits with an existing nonzero ledger. All repeated-square
operands and the old ledger are checked in the requested window. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Top

set_option maxHeartbeats 400000 in
theorem chargeP (w : Window) (n old pk : ℕ) (high : 256<w.hi)
    (wo : old.size ≤ (w.env 0).width)
    (wn : n.size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width)
    (wf : (arithmeticFee n).size ≤ (w.env 0).width) :
    PRule w MV.charge MV.billWrites
      [reg 44 0,reg 45 1,reg 46 2,reg 154 n,reg 216 old,reg 217 pk]
      [reg 216 (old+arithmeticFee n),reg 217 (max pk n)] 11 := by
  let P := Known [reg 44 0,reg 45 1,reg 46 2,reg 154 n,reg 216 old,reg 217 pk]
  let os : Ops := [.add 126 widthArg two,.mul 126 126 126,.mul 126 126 126,.mul 126 126 126,
    .const 127 64,.mul 126 126 127,.add ledger ledger 126]
  let Q (u : Memory) := u 154=(n : ℤ) ∧ u 217=(pk : ℤ) ∧ u 44=0
  have p1 : n+2 ≤ (n+2)^8 := Nat.le_self_pow (by decide) _
  have big : (n+2)^8 ≤ arithmeticFee n := by unfold arithmeticFee; omega
  have powBits (k : ℕ) (hk : k ≤ 8) : bits (((n : ℤ)+2)^k) ≤ (w.env 0).width := by
    have bound : bits (((n+2)^k : ℕ) : ℤ) ≤ (w.env 0).width := (Nat.size_le_size ((Nat.pow_le_pow_right (by omega : 1 ≤ n+2) hk).trans big)).trans wf
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using bound
  have bill : PFrag w (Layered.block os) MV.billWrites P Q 7 := by
    intro u h
    simp only [P,known_cons,known_nil,and_true,reg,scalar_holds] at h
    obtain ⟨z,_,twoU,arg,oldU,peakU⟩ := h
    have fr : SameOutside ({126,127,216} : Finset ℕ) u (evalBlock os u) := evalBlock_frame (by
      simp [os,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨_,7,Steps.block _ ?_,le_rfl,fr.mono (by decide),
      (fr 154 (by decide)).trans arg,(fr 217 (by decide)).trans peakU,(fr 44 (by decide)).trans z⟩
    simp [os,widthArg,two,ledger,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,arg,oldU,twoU]
    (repeat' apply And.intro) <;> first
      | exact Kern.ab_le (by omega) wf
      | exact wn
      | exact wo
      | window_close
      | skip
    · convert powBits 2 (by decide) using 1 <;> congr 1 <;> ring
    · convert powBits 4 (by decide) using 1 <;> congr 1 <;> ring
    · convert powBits 8 (by decide) using 1 <;> congr 1 <;> ring
    · have same : ((n : ℤ)+2)*((n : ℤ)+2)*(((n : ℤ)+2)*((n : ℤ)+2))*
          (((n : ℤ)+2)*((n : ℤ)+2)*(((n : ℤ)+2)*((n : ℤ)+2)))*64=(arithmeticFee n : ℤ) := by
        simp only [arithmeticFee,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]; ring
      rw [same]; exact wf
  let S (u : Memory) := Q u ∧ u 47=(n : ℤ)-pk
  have diff : PFrag w (op (.sub 47 154 217)) MV.billWrites Q S 1 := by
    intro u h
    refine ⟨_,1,Steps.atom (.sub 47 154 217) (by simp [Named.Op.lower]) ?_,le_rfl,?_,?_⟩
    · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2.1]
      (repeat' apply And.intro) <;> first | exact wn | exact wp | window_close
    · simpa [Named.Op.lower,bank,Op.eval] using
        (SameOutside.update_singleton u 47 (u 154-u 217)).mono (by decide : ({47}:Finset ℕ)⊆MV.billWrites)
    · simp [S,Q,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2]
  have select : PFrag w (.ifPos 47 (op (mov 217 154)) .skip) MV.billWrites S (fun _ => True) 3 := by
    intro u h
    have word : bits (u (47 : R).val) ≤ (w.env 0).width := by
      change bits (u 47) ≤ _; rw [h.2]; exact fillNatDiffBits wn wp
    by_cases good : 0<(n : ℤ)-pk
    · have st := Steps.atom (w := w) (m := u) (mov 217 154) (by simp [mov,Named.Op.lower]) (by
        simp [safeOp,mov,zero,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1.1,h.1.2.2]
        (repeat' apply And.intro) <;> first | exact wn | window_close)
      refine ⟨_,2,Steps.ifTrue (by change 0 < u 47; rwa [h.2]) high word st,by omega,?_,trivial⟩
      simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
        (SameOutside.update_singleton u 217 (u 154+u 44)).mono (by decide : ({217}:Finset ℕ)⊆MV.billWrites)
    · refine ⟨_,3,Steps.ifFalse (by change ¬0 < u 47; rwa [h.2]) high word (Steps.skip w u),le_rfl,?_,trivial⟩
      exact (SameOutside.refl _ u).update (by decide) 1
  have tail : PFrag w .skip MV.billWrites (fun _ => True) (fun _ => True) 0 :=
    fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,h⟩
  apply fillResultP ((bill.seq ((diff.seq select).seq tail)).fee (by omega))
  intro u h
  simp only [P,known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨v,st,fr,out⟩ := MV.charge_path u n old pk h.2.2.2.1 ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩ ⟨h.1,h.2.1,h.2.2.1⟩
  exact ⟨v,st,fr,(scalar_holds ..).mpr (by simpa [MV.ledger] using out.1),(scalar_holds ..).mpr (by simpa [MV.peak] using out.2),trivial⟩

open InstallWindow

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_meter_reads); (· intro i h; slide_meter_bounds)))
set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· install_meter_reads); (· intro i h; slide_meter_bounds)))
theorem chargeFrameP (w : Window) (fp n old pk : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (wn : n.size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width)
    (total : (old+arithmeticFee n).size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.charge 50 12 13) (SlideMemory.ledgerWrites fp)
      [reg 3 fp,field fp 50 n,field fp 12 old,field fp 13 pk]
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] 29 := by
  have wo := (Nat.size_le_size (Nat.le_add_right old (arithmeticFee n))).trans total
  have wm : (max pk n).size ≤ (w.env 0).width := by
    rcases le_total pk n with h|h
    · simpa only [max_eq_right h] using wn
    · simpa only [max_eq_left h] using wp
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(11+(3+(3+0))))))) ?_ (by omega)
  adv (constantsP w (by omega))
  adv (loadWordP w fp 50 n 154 hf frame wn)
  adv (loadWordP w fp 12 old 216 hf (by omega) wo)
  adv (loadWordP w fp 13 pk 217 hf (by omega) wp)
  apply Top.advanceP (chargeP w n old pk (by omega) wo wn wp ((Nat.size_le_size (Nat.le_add_left (arithmeticFee n) old)).trans total))
  · slide_meter_reads
  · intro i h
    have : MV.billWrites ⊆ SlideDescriptors.bank := by decide
    exact Finset.mem_union_left _ (this h)
  adv₂ (storeWordP w fp 12 (old+arithmeticFee n) 216 (by decide) hf (by omega) total)
  adv₂ (storeWordP w fp 13 (max pk n) 217 (by decide) hf (by omega) wm)
  exact Top.finishP (by slide_meter_reads)

theorem _root_.LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow.chargeFrameP (w : Window) (fp n : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (wn : n.size ≤ (w.env 0).width) (wf : (arithmeticFee n).size ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.charge 50 12 13) (SlideMemory.ledgerWrites fp)
      [reg 3 fp,field fp 50 n,field fp 12 0,field fp 13 0]
      [field fp 12 (arithmeticFee n),field fp 13 n] 29 := by
  simpa only [Nat.zero_add,Nat.zero_max] using ShortPage.chargeFrameP w fp n 0 0 hf frame wn (by simp) (by simpa using wf)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
