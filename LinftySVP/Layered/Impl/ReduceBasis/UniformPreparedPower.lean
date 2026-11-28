import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankKernels
import LinftySVP.Layered.Impl.ReduceBasis.MVRankCopiesDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

/-- Scalar power loop used with distinct result registers by rank startup
and representative preparation. Each doubled word is bounded before use. -/
theorem powerTwoIn (arg dst : R) (n T X : ℕ) (high : 52<dst.val) (different : arg.val≠dst.val)
    (room : 257≤T) (valN : n≤T) (pow : 2^n≤T) (aw : T.size≤X) :
    FragmentIn (powerTwo arg dst) {52,dst.val,ctl} (fun v => v arg.val=(n:ℤ) ∧ Literals v)
      (fun u => u dst.val=((2^n:ℕ):ℤ)) ⟨5+5*n,T,X⟩ := by
  apply runWithSpec (fun v h => powerTwo_path arg dst n v h.1 h.2 high different)
  rintro w fit v ⟨entry,lit⟩
  have cap := room.trans fit.1
  have rd (a : ℕ) (h : a≤T) : addressBits a≤(w.env 0).width := (Nat.size_le_size h).trans (aw.trans fit.2)
  have zeroW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have oneW : bits (1:ℤ)≤(w.env 0).width := rd 1 (by omega)
  let init : Ops := [.const dst 1,mov 52 arg]
  let step : Ops := [.add dst dst dst,dec 52]
  let a := evalBlock init v
  have safe : safeBlock w init v := by
    simp [init,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
      different,show 44≠dst.val by omega,entry,lit.1,rd n valN,oneW,zeroW,dst.isLt.trans cap,arg.isLt.trans cap] <;> omega
  have initA : a 52=(n:ℤ) ∧ a dst.val=1 ∧ a 45=1 := by
    simp [a,init,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,different,entry,lit.1,lit.2.1,
      show 44≠dst.val by omega,show 45≠dst.val by omega,show dst.val≠52 by omega]
  have go (k e : ℕ) (sum : k+e=n) (m : Memory) (num : m 52=(k:ℤ))
      (value : m dst.val=((2^e:ℕ):ℤ)) (oneV : m 45=1) : ∃ u j, Steps w (.whilePos 52 (block step)) m u j := by
    induction k generalizing e m with
    | zero => exact ⟨_,_,Steps.whileDone (by change ¬0 < m 52; rw [num]; decide) cap (num ▸ zeroW)⟩
    | succ k ih =>
      let b := (evalBlock step m).update ctl 1
      have kW : bits ((k:ℤ)+1)≤(w.env 0).width := by
        have nW : bits ((k+1:ℕ):ℤ)≤(w.env 0).width := rd _ (by omega)
        simpa only [Nat.cast_add,Nat.cast_one] using nW
      have ev : 2^e ≤ T := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤n)).trans pow
      have vW : bits ((2:ℤ)^e)≤(w.env 0).width := by
        have h : bits (((2^e:ℕ):ℤ))≤(w.env 0).width := rd _ ev
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
      have ok : safeBlock w step m := by
        simp [step,dec,one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
          num,value,oneV,show 52≠dst.val by omega,show 45≠dst.val by omega,dst.isLt.trans cap,rd _ ev,vW,oneW,kW] <;> omega
      have nb : b 52=(k:ℤ) ∧ b dst.val=((2^(e+1):ℕ):ℤ) ∧ b 45=1 := by
        simp [b,step,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
          show 52≠dst.val by omega,show 45≠dst.val by omega,show dst.val≠52 by omega,
          show dst.val≠256 by have := dst.isLt; omega,num,value,oneV,pow_succ]
        ring
      obtain ⟨u,j,more⟩ := ih (e+1) (by omega) b nb.1 nb.2.1 nb.2.2
      have guard : bits (m 52)≤(w.env 0).width := num ▸ rd _ (by omega)
      exact ⟨_,_,Steps.whileMore (by change 0 < m 52; rw [num]; positivity) cap guard (Steps.block step ok) more⟩
  obtain ⟨u,k,loop⟩ := go n 0 (by omega) a initA.1 (by simpa using initA.2.1) initA.2.2
  have path : Steps w (powerTwo arg dst) v u _ := (Steps.block init safe).seq (loop.seq (Steps.skip _ _))
  have fee := powerTwo_count arg dst n v entry lit high different
  rw [Executed.of_steps path] at fee
  exact ⟨_,_,path,fee.le⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
