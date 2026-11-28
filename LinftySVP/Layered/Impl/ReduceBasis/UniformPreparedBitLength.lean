import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open private MV.abs_start from LinftySVP.Layered.Impl.ReduceBasis.MVScalarPaths
set_option linter.unusedSimpArgs false

private def bitTick : Ops := [.ediv 50 50 two,inc 51]

private theorem bitLoopRun {w : Window} {X N : ℕ} (cap : 257 ≤ w.hi) (wide : X ≤ (w.env 0).width)
    (w2 : 2≤X) (feeW : N.size≤X) (k acc : ℕ) (valW : k.size≤X) (room : acc+k.size≤N)
    (v : Memory) (lit : Literals v) (rem : v 50=(k:ℤ)) (idx : v 51=(acc:ℤ)) :
    ∃ u n, Steps w (.whilePos (50 : R) (block bitTick)) v u n ∧ Literals u ∧ u 51=((acc+k.size : ℕ) : ℤ) := by
  induction k using Nat.strong_induction_on generalizing acc v with
  | h k ih =>
    have word : bits (v 50) ≤ (w.env 0).width := rem ▸ valW.trans wide
    by_cases zero : k=0
    · subst k
      refine ⟨_,_,Steps.whileDone (by change ¬0<v 50; rw [rem]; decide) cap word,?_,?_⟩
      · simpa [Literals,Finsupp.update_apply,show ctl=256 from rfl] using lit
      · simpa [Finsupp.update_apply,show ctl=256 from rfl] using idx
    have pos : 0<k := by omega
    have size := Gamma.Range.size_halve pos
    have accW : addressBits acc ≤ (w.env 0).width := (Nat.size_le_size (by omega : acc≤N)).trans (feeW.trans wide)
    have oneW : bits (1:ℤ) ≤ (w.env 0).width := (by omega : 1≤X).trans wide
    have twoW : bits (2:ℤ) ≤ (w.env 0).width := w2.trans wide
    have safe : safeBlock w bitTick v := by
      simp [bitTick,two,one,inc,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,
        Finsupp.update_apply,lit.2.2,lit.2.1,rem,idx,show addressBits k ≤ _ from valW.trans wide,accW,oneW,twoW] <;> omega
    let b := (evalBlock bitTick v).update ctl 1
    have next : Literals b ∧ b 50=((k/2:ℕ):ℤ) ∧ b 51=((acc+1:ℕ):ℤ) := by
      simp [b,bitTick,Literals,two,one,inc,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
        lit.1,lit.2.1,lit.2.2,rem,idx,Int.natCast_ediv]
    obtain ⟨u,j,tail,lu,last⟩ := ih (k/2) (Nat.div_lt_self pos (by decide)) (acc+1) (by omega) (by omega) b
      next.1 next.2.1 next.2.2
    exact ⟨_,_,Steps.whileMore (by change 0<v 50; rw [rem]; positivity) cap word (Steps.block _ safe) tail,lu,by
      simpa only [show acc+1+(k/2).size=acc+k.size by omega] using last⟩

theorem bitLengthIn (src dst : R) (z : ℤ) :
    FragmentIn (bitLength src dst) (insert dst.val integerScratch) (fun u => Literals u ∧ u src.val=z)
      (fun u => u dst.val=(bits z : ℤ)) ⟨9+5*bits z,257,max 2 (bits z)⟩ := by
  apply runWithSpec (fun u h => by
    obtain ⟨v,ref,fr,out⟩ := bitLength_path src dst u h.1
    exact ⟨v,ref,fr,by change v dst.val=(z.natAbs.size : ℤ); rw [h.2] at out; exact out⟩)
  rintro w fit u ⟨lit,read⟩
  have cap : 257 ≤ w.hi := fit.1
  have wide : max 2 (bits z) ≤ (w.env 0).width := fit.2
  have wz := (le_max_right ..).trans wide
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have srcH := src.isLt.trans cap
  have first : ∃ a k, Steps w (.ifPos src (op (mov 50 src)) (op (.sub 50 zero src))) u a k := by
    by_cases pos : 0<z
    · refine ⟨_,_,Steps.ifTrue (read ▸ pos) cap (read ▸ wz) (Steps.atom _ (by simp [mov,Named.Op.lower]) ?_)⟩
      simp [mov,zero,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,lit.1,wz,w0,srcH] <;> omega
    · refine ⟨_,_,Steps.ifFalse (read ▸ pos) cap (read ▸ wz) (Steps.atom _ (by simp [Named.Op.lower]) ?_)⟩
      simp [zero,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,lit.1,wz,w0,srcH] <;> omega
  obtain ⟨a,k,sign⟩ := first
  obtain ⟨a',old,fr,mag⟩ := MV.abs_start src u lit
  obtain rfl : a=a' := old.memory sign
  let c := a.update 51 0
  have boot : Steps w (op (.const 51 0)) a c 1 :=
    constStep 51 0 cap w0
  have fr' := fr.update (by decide : 51 ∈ integerScratch) 0
  have lc := local_literals (fr'.mono (by decide : integerScratch⊆locals 52)) lit
  have magC : c 50=(z.natAbs : ℤ) := by simpa [c,Finsupp.update_apply,read] using mag
  have selfSize : (bits z).size ≤ bits z := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨b,j,loop,lb,ans⟩ := bitLoopRun (N := bits z) cap wide (le_max_left ..) (selfSize.trans (le_max_right ..))
    z.natAbs 0 (le_max_right ..) (by change 0+z.natAbs.size ≤ z.natAbs.size; omega) c lc magC (by simp [c])
  have last : b 51=(bits z : ℤ) := by change b 51=(z.natAbs.size : ℤ); simpa using ans
  have done : safeOp w b ((mov dst 51).lower bank 0) := by
    have d := dst.isLt.trans cap
    have val : addressBits (bits z) ≤ (w.env 0).width := selfSize.trans wz
    simp [mov,zero,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,last,lb.1,w0,val,d] <;> omega
  have fin := Steps.atom _ (by simp [mov,Named.Op.lower]) done
  have path : Steps w (bitLength src dst) u _ _ := sign.seq (boot.seq (loop.seq (fin.seq (Steps.skip _ _))))
  obtain ⟨bd,paid⟩ := SlideMeasure.bitMeter src dst z
  obtain ⟨v,_,ref,fee,_⟩ := paid bd.window bd.fits_window u ⟨lit,read⟩
  exact ⟨_,_,path,(SlideFuel.count_unique path ref).le.trans fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
