import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical
import LinftySVP.Layered.Impl.Gamma.Range

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

def Literals (m : Memory) := m 44=0 ∧ m 45=1 ∧ m 46=2
def integerScratch : Finset ℕ := {50,51,ctl}

private theorem halve_loop (x c : ℕ) (m : Memory) (lit : Literals m) (src : m 50=(x : ℤ))
    (acc : m 51=(c : ℤ)) :
    ∃ v, Physical (.whilePos 50 (block [.ediv 50 50 two,inc 51])) m v ∧
      SameOutside integerScratch m v ∧ v 51=((c+x.size : ℕ) : ℤ) := by
  induction x using Nat.strong_induction_on generalizing m c with
  | h x ih =>
    rcases lit with ⟨z,o,t⟩
    by_cases ex : x=0
    · subst x
      refine ⟨_,Physical.stop (by simp [src]),(SameOutside.refl _ _).update (by decide) 1,?_⟩
      simp [Finsupp.update_apply,show ctl=256 from rfl,acc]
    · have pos : 0<x := Nat.pos_of_ne_zero ex
      let os : Ops := [.ediv 50 50 two,inc 51]
      let u := (evalBlock os m).update ctl 1
      have go := Physical.blockRun os m (by simp [os,inc,Named.Op.lower])
      have touch : writesIn integerScratch os m := by
        simp [os,inc,writesIn,integerScratch,Named.Op.lower,bank,Op.writeAddress]
      have fr := (evalBlock_frame touch).update (by decide : ctl∈integerScratch) 1
      have vl : Literals u :=
        ⟨(fr 44 (by decide)).trans z,(fr 45 (by decide)).trans o,(fr 46 (by decide)).trans t⟩
      have y : u 50=((x/2 : ℕ) : ℤ) := by
        simp [u,os,inc,two,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,src,t]
      have a : u 51=((c+1 : ℕ) : ℤ) := by
        simp [u,os,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,acc,o]
      obtain ⟨v,loop,far,res⟩ := ih (x/2) (Nat.div_lt_self pos (by decide)) _ u vl y a
      refine ⟨v,Physical.more (src ▸ by exact_mod_cast pos) go loop,fr.trans far,?_⟩
      rw [Gamma.Range.size_halve pos]
      convert res using 2 <;> omega

private theorem abs_start (src : R) (m : Memory) (lit : Literals m) :
    let z := m src.val
    ∃ v, Physical (.ifPos src (op (mov 50 src)) (op (.sub 50 zero src))) m v ∧
      SameOutside integerScratch m v ∧ v 50=(z.natAbs : ℤ) := by
  intro z
  have zz := lit.1
  by_cases pos : 0 < m src.val
  · have p := Physical.instruction (mov 50 src) m (by simp [mov,Named.Op.lower])
    refine ⟨_,Physical.yes pos p,?_,?_⟩
    · exact (SameOutside.refl _ _).update (by decide : 50∈integerScratch) _
    · simp [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zz,z,Int.natCast_natAbs,abs_of_pos pos]
  · have p := Physical.instruction (.sub 50 zero src) m (by simp [Named.Op.lower])
    refine ⟨_,Physical.no pos p,?_,?_⟩
    · exact ((SameOutside.refl _ _).update (by decide : 50∈integerScratch) _).update (by decide) 1
    · simp [zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,zz,z,
        Int.natCast_natAbs,abs_of_nonpos (le_of_not_gt pos)]

/-- Unconditional functional execution for the bit-size primitive used by all
width and dyadic-level scans. Negative words, zero and aliased dst are allowed. -/
theorem bitLength_path (src dst : R) (m : Memory) (lit : Literals m) :
    ∃ v, Physical (bitLength src dst) m v ∧ SameOutside (insert dst.val integerScratch) m v ∧
      v dst.val=((m src.val).natAbs.size : ℤ) := by
  obtain ⟨s,first,f1,x⟩ := abs_start src m lit
  let u := s.update 51 0
  have init : Physical (op (.const 51 0)) s u := Physical.instruction _ _ (by simp [Named.Op.lower])
  have f2 : SameOutside integerScratch m u := f1.update (by decide) 0
  have iu : Literals u := ⟨(f2 44 (by decide)).trans lit.1,(f2 45 (by decide)).trans lit.2.1,
    (f2 46 (by decide)).trans lit.2.2⟩
  obtain ⟨v,loop,f3,ans⟩ := halve_loop (m src.val).natAbs 0 u iu
    (by simpa [u,Finsupp.update_apply] using x) (by simp [u])
  have f4 := f2.trans f3
  have vz := (f4 44 (by decide)).trans lit.1
  have finish := Physical.instruction (mov dst 51) v (by simp [mov,Named.Op.lower])
  refine ⟨_,first.seq (init.seq (loop.seq (finish.seq (Physical.skip _)))),?_,?_⟩
  · simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
      (f4.mono (Finset.subset_insert dst.val integerScratch)).update (Finset.mem_insert_self ..) (v 51+v 44)
  · simpa [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,vz] using ans

/-- Canonical cross multiplication, with identical actions on exact ties. -/
theorem qlt_path {a b : R} {m : Memory} {x y : ℚ} (ap : Rational.Pair m a.val x)
    (bp : Rational.Pair m b.val y) (noWrapA : (a+1).val=a.val+1) (noWrapB : (b+1).val=b.val+1)
    (ad : (a+1).val≠48) (bf : b.val≠48)
    :
    let os : Ops := [.mul addr a (b+1),.mul aux b (a+1),.sub flag aux addr]
    let u := evalBlock os m
    (0<u flag.val ↔ x<y) ∧ Physical (block os) m u ∧ SameOutside {47,48,49} m u := by
  intro os u
  refine ⟨?_,Physical.blockRun _ _ (by simp [os,Named.Op.lower]),evalBlock_frame ?_⟩
  · rw [Rat.lt_iff x y]
    simp [u,os,flag,aux,addr,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      bf,ad,noWrapA ▸ ap.den,noWrapB ▸ bp.den,ap.num,bp.num]
  · simp [os,flag,aux,addr,writesIn,Named.Op.lower,bank,Op.writeAddress]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
