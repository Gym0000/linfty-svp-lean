import LinftySVP.Layered.Impl.Preprocess.Layout

/-! The radius test cross-multiplies signed numerators and positive
denominators. The summation uses unreduced pairs, so it has a fixed cost per
column. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit
open scoped Classical

namespace Radius

structure Fraction where
  num : ℤ
  den : ℕ
  positive : 0 < den

def Fraction.value (p : Fraction) : ℚ := (p.num : ℚ)/p.den

def Fraction.zero : Fraction := ⟨0,1,by decide⟩

def Fraction.width (p : Fraction) (W : ℕ) : Prop :=
  bits p.num ≤ W ∧ bits (p.den : ℤ) ≤ W

def Fraction.atRegs (p : Fraction) (m : Memory) (r : ℕ) : Prop :=
  m r = p.num ∧ m (r+1) = (p.den : ℤ)

def Fraction.absOf (q : ℚ) : Fraction := ⟨|q.num|,q.den,q.den_pos⟩

def Fraction.plus (p q : Fraction) : Fraction :=
  ⟨p.num*q.den+q.num*p.den,p.den*q.den,Nat.mul_pos p.positive q.positive⟩

def Fraction.diff (p q : Fraction) : ℤ := p.num*q.den-q.num*p.den

def Fraction.take (p q : Fraction) : Fraction := if 0 < q.diff p then q else p

theorem Fraction.abs_value (q : ℚ) : (absOf q).value = |q| := by
  have eq := congrArg abs (Rat.num_div_den q)
  rw [abs_div,abs_of_pos (show (0:ℚ) < q.den by exact_mod_cast q.den_pos),← Int.cast_abs] at eq
  exact eq
 
theorem Fraction.plus_value (p q : Fraction) : (p.plus q).value = p.value+q.value := by
  have p0 : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.positive.ne'
  have q0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.positive.ne'
  simp only [plus,value,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

theorem Fraction.diff_pos (p q : Fraction) : 0 < p.diff q ↔ q.value < p.value := by
  unfold value diff
  rw [sub_pos,div_lt_div_iff₀ (by exact_mod_cast q.positive) (by exact_mod_cast p.positive)]
  exact_mod_cast (Iff.rfl : q.num * (p.den : ℤ) < p.num * (q.den : ℤ) ↔ _)

theorem Fraction.take_value (p q : Fraction) : (p.take q).value = max p.value q.value := by
  by_cases h : p.value < q.value
  · rw [take,ite_eq_left ((q.diff_pos p).mpr h),max_eq_right h.le]
  · rw [take,ite_eq_right (mt (q.diff_pos p).mp h),max_eq_left (le_of_not_gt h)]

theorem Fraction.take_width {p q : Fraction} {B : ℕ} (hp : p.width B) (hq : q.width B) :
    (p.take q).width B := by
  unfold take
  split <;> assumption

theorem Fraction.plus_width {p q : Fraction} {A B : ℕ} (hp : p.width A) (hq : q.width B) :
    (p.plus q).width (A+B+1) := by
  have h := (Random.bits_mul_le p.num (q.den : ℤ)).trans (Nat.add_le_add hp.1 hq.2)
  have j := (Random.bits_mul_le q.num (p.den : ℤ)).trans
    (by have := Nat.add_le_add hq.1 hp.2; omega : bits q.num+bits (p.den : ℤ) ≤ A+B)
  refine ⟨Random.bits_add_le _ _ h j,?_⟩
  change bits ((p.den*q.den : ℕ) : ℤ) ≤ _
  rw [Nat.cast_mul]
  exact (Random.bits_mul_le ..).trans (by have := Nat.add_le_add hp.2 hq.2; omega)

theorem Fraction.diff_width {p q : Fraction} {A B : ℕ} (hp : p.width A) (hq : q.width B) :
    bits (p.diff q) ≤ A+B+1 := by
  have h := (Random.bits_mul_le p.num (q.den : ℤ)).trans (Nat.add_le_add hp.1 hq.2)
  have j := (Random.bits_mul_le q.num (p.den : ℤ)).trans
    (by have := Nat.add_le_add hq.1 hp.2; omega : bits q.num+bits (p.den : ℤ) ≤ A+B)
  exact Random.bits_sub_le _ _ h j

private def absolute : Text := .ifPos 48 (.atom (.add 46 48 10)) .skip
def absCode : Text := .seq (block [.sub 48 10 46]) absolute
def absRegs : Finset ℕ := {46,48,ctl}

theorem abs_run {w : Window} {m : Memory} (num : ℤ) (value : m 46 = num)
    (zero : m 10 = 0) (nw : bits num ≤ (w.env 0).width) (room : 256 < w.hi) :
    ∃ u k, Steps w absCode m u k ∧ k ≤ 4 ∧ SameOutside absRegs m u ∧ u 46 = |num| := by
  let ops : Ops := [.sub 48 10 46]
  let t := evalBlock ops m
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      value,zero,show bits 0 = 0 from rfl]
    omega
  have f : SameOutside absRegs m t := evalBlock_frame (by
    simp [absRegs,ops,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have tn : t 48 = -num := by simp [t,ops,evalBlock,Named.Op.lower,bank,Op.eval,value,zero]
  have tw : bits (t 48) ≤ (w.env 0).width := by
    rw [tn]
    simpa only [FasterSVP.RAM.bits,Int.natAbs_neg] using nw
  have tz := (f 10 (by decide)).trans zero
  by_cases neg : num < 0
  · have pos : 0 < t 48 := by rw [tn]; omega
    have checked : safeOp w t ((Named.Op.add (46 : Reg) 48 10).lower bank 0) := by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,tz,tw,show bits 0 = 0 from rfl]
      omega
    have step := Steps.ifTrue (r := (48 : Reg)) (b := .skip) pos room tw
      (Steps.atom (.add 46 48 10) (by intro d h; cases h) checked)
    refine ⟨_,3,(Steps.block ops safe).seq step,by decide,
      (f.update (by decide : 46 ∈ absRegs) _),?_⟩
    simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tn,tz,abs_of_neg neg]
  · have off : ¬0 < t 48 := by rw [tn]; omega
    refine ⟨_,4,(Steps.block ops safe).seq (Steps.ifFalse (a := .atom (.add 46 48 10))
      off room tw (Steps.skip w t)),le_rfl,f.update (by decide : ctl ∈ absRegs) _,?_⟩
    simp [Finsupp.update_apply,show ctl = 256 from rfl,t,ops,evalBlock,Named.Op.lower,bank,Op.eval,
      value,abs_of_nonneg (le_of_not_gt neg)]

private def diffOps : Ops := [.mul 50 46 45,.mul 51 44 47,.sub 50 50 51]
private def takeOps : Ops := [.add 44 46 10,.add 45 47 10]
def selectMax : Text := .seq (block diffOps) (.ifPos 50 (block takeOps) .skip)
def maxRegs : Finset ℕ := {44,45,50,51,ctl}

local macro "rat_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,
    bank,Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands,Finsupp.update_apply,
    show ctl = 256 from rfl, *] <;> omega)

theorem max_run {w : Window} {m : Memory} {B : ℕ} (p q : Fraction)
    (old : p.atRegs m 44) (new : q.atRegs m 46) (wp : p.width B) (wq : q.width B)
    (zero : m 10 = 0) (room : 256 < w.hi) (wide : 2*B+1 ≤ (w.env 0).width) :
    ∃ u, Steps w selectMax m u 6 ∧ SameOutside maxRegs m u ∧ (p.take q).atRegs u 44 := by
  obtain ⟨pn,pd⟩ := old
  obtain ⟨qn,qd⟩ := new
  change m 45 = (p.den : ℤ) at pd
  change m 47 = (q.den : ℤ) at qd
  have pN := wp.1; have pD : addressBits p.den ≤ B := wp.2; have qN := wq.1; have qD : addressBits q.den ≤ B := wq.2
  have product₁ : bits (q.num*(p.den : ℤ)) ≤ bits q.num+addressBits p.den := Random.bits_mul_le ..
  have product₂ : bits (p.num*(q.den : ℤ)) ≤ bits p.num+addressBits q.den := Random.bits_mul_le ..
  have zeroW : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  let t := evalBlock diffOps m
  have safe : safeBlock w diffOps m := by unfold diffOps; rat_eval
  have frame : SameOutside maxRegs m t := evalBlock_frame (by unfold maxRegs diffOps; rat_eval)
  have d : t 50 = q.diff p := by unfold t diffOps Fraction.diff; rat_eval
  have wb : bits (t 50) ≤ (w.env 0).width :=
    d ▸ (Fraction.diff_width wq wp).trans (by omega)
  have n' := (frame 46 (by decide)).trans qn
  have d' := (frame 47 (by decide)).trans qd
  have z' := (frame 10 (by decide)).trans zero
  by_cases h : 0 < q.diff p
  · have safet : safeBlock w takeOps t := by unfold takeOps; rat_eval
    have o : SameOutside maxRegs t (evalBlock takeOps t) :=
      evalBlock_frame (by unfold maxRegs takeOps; rat_eval)
    refine ⟨_,(Steps.block _ safe).seq (Steps.ifTrue (r := (50 : Reg))
      (b := .skip) (d ▸ h) room wb (Steps.block _ safet)),frame.trans o,?_⟩
    rw [Fraction.take,ite_eq_left h]
    change evalBlock takeOps t 44 = _ ∧ evalBlock takeOps t 45 = _
    constructor <;> (unfold takeOps; rat_eval)
  · have localKeep : SameOutside maxRegs t (t.update ctl 1) :=
      (SameOutside.refl _ _).update (by decide) 1
    refine ⟨_,(Steps.block _ safe).seq (Steps.ifFalse (r := (50 : Reg))
      (a := block takeOps) (d ▸ h) room wb (Steps.skip w t)),frame.trans localKeep,?_⟩
    rw [Fraction.take,ite_eq_right h]
    change (t.update ctl 1) 44 = _ ∧ (t.update ctl 1) 45 = _
    constructor <;> (unfold t diffOps; rat_eval)

def plusOps : Ops := [.mul 50 38 45,.mul 51 44 39,.add 38 50 51,.mul 39 39 45]
def plusRegs : Finset ℕ := {38,39,50,51}

theorem plus_run {w : Window} {m : Memory} {A B : ℕ} (p q : Fraction)
    (acc : p.atRegs m 38) (col : q.atRegs m 44) (wp : p.width A) (wq : q.width B)
    (room : 256 < w.hi) (wide : A+B+1 ≤ (w.env 0).width) :
    let u := evalBlock plusOps m
    Steps w (block plusOps) m u 4 ∧ SameOutside plusRegs m u ∧ (p.plus q).atRegs u 38 := by
  obtain ⟨pn,pd⟩ := acc
  obtain ⟨qn,qd⟩ := col
  change m 39 = (p.den : ℤ) at pd
  change m 45 = (q.den : ℤ) at qd
  have pn' := wp.1; have pd' : addressBits p.den ≤ A := wp.2; have qn' := wq.1; have qd' : addressBits q.den ≤ B := wq.2
  have product₁ : bits (p.num*(q.den : ℤ)) ≤ bits p.num+addressBits q.den := Random.bits_mul_le ..
  have product₂ : bits (q.num*(p.den : ℤ)) ≤ bits q.num+addressBits p.den := Random.bits_mul_le ..
  have touches : writesIn plusRegs plusOps m := by unfold plusOps plusRegs; rat_eval
  refine ⟨Steps.block plusOps (by (unfold plusOps; rat_eval)),evalBlock_frame touches,?_⟩
  change evalBlock plusOps m 38 = _ ∧ evalBlock plusOps m 39 = _
  constructor <;> (unfold plusOps Fraction.plus; rat_eval)

end Radius
end LinftySVP.Layered.Main.Impl.Preprocess
