import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private theorem fillSizeSelf (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private def fillDigits (k acc : ℕ) (u : Memory) := Literals u ∧ u 50=(k : ℤ) ∧ u 51=(acc : ℤ)

private theorem fillBitLoopP (w : Window) (k acc : ℕ) (high : 256<w.hi)
    (wk : k.size ≤ (w.env 0).width) (wa : (acc+k.size).size ≤ (w.env 0).width) :
    PFrag w (.whilePos 50 (Layered.block [.ediv 50 50 two,inc 51])) {50,51,ctl}
      (fillDigits k acc) (fillDigits 0 (acc+k.size)) (3+5*k.size) := by
  induction k using Nat.strong_induction_on generalizing acc with
  | h k ih =>
    have clear (k acc) (u) (h : fillDigits k acc u) : fillDigits k acc (u.update ctl 1) := by
      simpa [fillDigits,Literals,show ctl=256 from rfl,Finsupp.update_apply] using h
    by_cases z : k=0
    · subst k
      simpa using Kern.donePF (w := w) (x := 0) (by decide)
        (fun _ (h : fillDigits 0 acc _) => h.2.1) high
        (by change (0:ℤ).natAbs.size ≤ _; simp) (by simp) (clear 0 acc)
    · have pos : 0<k := by omega
      have tag := Gamma.Range.size_halve pos
      have ac : acc.size ≤ (w.env 0).width := (Nat.size_le_size (Nat.le_add_right ..)).trans wa
      have step : PFrag w (Layered.block [.ediv 50 50 two,inc 51]) {50,51,ctl}
          (fillDigits k acc) (fillDigits (k/2) (acc+1)) 2 := by
        intro u h
        refine ⟨_,2,Steps.block _ ?_,le_rfl,?_,?_⟩
        · simp [safeBlock,safeOp,inc,two,one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
            Op.eval,Finsupp.update_apply,h.1.2.1,h.1.2.2,h.2.1,h.2.2]
          (repeat' apply And.intro) <;> first | exact wk | exact ac | window_close
        · exact evalBlock_frame (by simp [inc,two,one,writesIn,Named.Op.lower,bank,Op.writeAddress])
        · simp [fillDigits,Literals,inc,two,one,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
            h.1.1,h.1.2.1,h.1.2.2,h.2.1,h.2.2,Int.natCast_ediv]
      have next := ih (k/2) (Nat.div_lt_self pos (by decide)) (acc+1)
        ((Nat.size_le_size (Nat.div_le_self ..)).trans wk)
        (by
          have e : acc+1+(k/2).size=acc+k.size := by omega
          rwa [e])
      have all := Kern.morePF (r := 50) (x := (k : ℤ)) (by positivity)
        (fun _ (h : fillDigits k acc _) => h.2.1) high wk (by simp)
        (clear (k/2) (acc+1)) step next
      have after : acc+1+(k/2).size=acc+k.size := by omega
      rw [after] at all
      exact all.fee (by omega)

private theorem fillBitSignP (w : Window) (src : R) (x : ℤ) (high : 256<w.hi)
    (wide : bits x ≤ (w.env 0).width) :
    PFrag w (.ifPos src (op (mov 50 src)) (op (.sub 50 zero src))) {50,ctl}
      (fun u => Literals u ∧ u src.val=x) (fun u => Literals u ∧ u 50=(x.natAbs : ℤ)) 4 := by
  intro u h
  by_cases pos : 0<x
  · have st := Steps.atom (w := w) (m := u) (mov 50 src) (by simp [mov,Named.Op.lower]) (by
      simp [safeOp,mov,zero,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2,h.1.1]
      (repeat' apply And.intro) <;> first | exact wide | window_close)
    refine ⟨_,2,Steps.ifTrue (h.2 ▸ pos) high (h.2 ▸ wide) st,by omega,?_,?_⟩
    · simpa [mov,zero,Op.eval,Named.Op.lower,bank] using
        (SameOutside.refl ({50,ctl} : Finset ℕ) u).update (by simp : 50∈({50,ctl} : Finset ℕ)) (u src.val+u 44)
    · simp [Literals,mov,zero,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
        h.1.1,h.1.2.1,h.1.2.2,h.2,Int.natAbs_of_nonneg pos.le]
  · have st := Steps.atom (w := w) (m := u) (.sub 50 zero src) (by simp [Named.Op.lower]) (by
      simp [safeOp,zero,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2,h.1.1]
      (repeat' apply And.intro) <;> first | exact wide | window_close)
    refine ⟨_,4,Steps.ifFalse (h.2 ▸ pos) high (h.2 ▸ wide) st,le_rfl,?_,?_⟩
    · simpa [zero,Op.eval,Named.Op.lower,bank] using
        ((SameOutside.refl ({50,ctl} : Finset ℕ) u).update (by simp : 50∈({50,ctl} : Finset ℕ)) (u 44-u src.val)).update (by simp : ctl∈({50,ctl} : Finset ℕ)) 1
    · have eq : (x.natAbs : ℤ) = -x := by omega
      simp [Literals,zero,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,
        h.1.1,h.1.2.1,h.1.2.2,h.2,eq,show ctl=256 from rfl]

theorem fillBitMeterP (w : Window) (src dst : R) (x : ℤ) (high : 256<w.hi)
    (wide : bits x ≤ (w.env 0).width) :
    PFrag w (MV.bitLength src dst) (SlideMeasure.bitsWrites dst) (fun u => Literals u ∧ u src.val=x)
      (fun u => u dst.val=(x.natAbs.size : ℤ)) (9+5*x.natAbs.size) := by
  let E := SlideMeasure.bitsWrites dst
  let P (u : Memory) := Literals u ∧ u 50=(x.natAbs : ℤ)
  let Q := fillDigits 0 x.natAbs.size
  have sub : ({50,ctl} : Finset ℕ)⊆E := by intro i h; simp [E,SlideMeasure.bitsWrites] at *; tauto
  have first := (fillBitSignP w src x high wide).weaken (fun _ h => h) (fun _ _ _ _ h => h) sub le_rfl
  have init : PFrag w (op (.const 51 0)) E P (fillDigits x.natAbs 0) 1 := by
    intro u h
    refine ⟨_,1,Steps.atom (.const 51 0) (by simp [Named.Op.lower]) ?_,le_rfl,?_,?_⟩
    · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]; window_close
    · change SameOutside _ u (u.update 51 0)
      exact (SameOutside.refl _ u).update (by simp [E,SlideMeasure.bitsWrites]) _
    · simp [fillDigits,Literals,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1,h.1.2.1,h.1.2.2,h.2]
  have loop := (fillBitLoopP w x.natAbs 0 high wide
    (by simpa using (fillSizeSelf x.natAbs.size).trans wide)).weaken (D' := E) (f' := 3+5*x.natAbs.size) (fun _ h => h)
    (Q' := Q) (fun _ _ _ _ h => by simpa [Q] using h)
    (by intro i h; simp [E,SlideMeasure.bitsWrites] at *; tauto) le_rfl
  have move : PFrag w (.seq (op (mov dst 51)) .skip) E Q (fun u => u dst.val=(x.natAbs.size : ℤ)) 1 := by
    intro u h
    have sz : x.natAbs.size.size ≤ (w.env 0).width := (fillSizeSelf x.natAbs.size).trans wide
    have st := Steps.atom (w := w) (m := u) (mov dst 51) (by simp [mov,Named.Op.lower]) (by
      simp [safeOp,mov,zero,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1.1,h.2.2]
      (repeat' apply And.intro) <;> first | exact sz | window_close)
    refine ⟨_,1,st.seq (Steps.skip w _),le_rfl,?_,?_⟩
    · simpa [mov,zero,Op.eval,Named.Op.lower,bank] using
        (SameOutside.refl E u).update (by simp [E,SlideMeasure.bitsWrites] : dst.val∈E) (u 51+u 44)
    · simp [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1,h.2.2]
  exact (first.seq (init.seq (loop.seq move))).fee (by omega)

open SlideMemory in
theorem fillBitsP (w : Window) (src dst : R) (x : ℤ) (high : 256<w.hi)
    (wide : bits x ≤ (w.env 0).width) :
    PRule w (MV.bitLength src dst) (SlideMeasure.bitsWrites dst)
      [scalar src.val x,reg 44 0,reg 45 1,reg 46 2] [reg dst.val x.natAbs.size] (9+5*x.natAbs.size) := by
  apply (fillBitMeterP w src dst x high wide).weaken
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    exact ⟨h.2,h.1⟩
  · intro _ _ _ _ h; exact ⟨(scalar_holds ..).mpr h,trivial⟩
  · exact fun _ h => h
  · exact le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
