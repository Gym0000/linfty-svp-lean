import LinftySVP.Layered.Impl.Build.Logic
import LinftySVP.Layered.Impl.Kit

/-! A difference of two reached representatives requires at most one basis column per
coordinate. The decision uses the sign of a signed determinant quotient, also at a cell boundary. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCoset
open Algorithm Structured Model Kit

private theorem shift_rep {n S} (d : GridData n) {v : Vec n}
    (hv : Except.ok v ∈ (shift S d).value.support) : ∃ u, v = reduceCoset d.gamma.basis u := by
  obtain ⟨i,_,hi⟩ := andThen_ok hv
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hi
  exact ⟨_,hi⟩

private theorem node_rep {r a d k c} (h : NodeAt r a d k c) : ∃ u, c = reduceCoset d.gamma.basis u := by
  cases h with
  | root he reach =>
    obtain ⟨g,_,ret⟩ := reach
    obtain ⟨rfl,hv⟩ := root_return ret
    exact shift_rep _ hv
  | left _ hv => exact shift_rep _ hv
  | right _ _ => exact ⟨_,rfl⟩

private theorem inverse_frac {n} {A : RationalBasis n} (regular : A.det ≠ 0) (u : Vec n) (i : Fin n) :
    (rationalInverse A).mulVec (reduceCoset A u) i = Int.fract ((rationalInverse A).mulVec u i) := by
  rw [reduceCoset,Matrix.mulVec_sub,Matrix.mulVec_mulVec]
  have inv : rationalInverse A * A = 1 := by rw [rationalInverse_eq,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr regular)]
  rw [inv,Matrix.one_mulVec]
  rfl

/-- For integral numerator and signed denominator, produce the correction bit at register 23. -/
def signCode : Text := .seq (block [.mul 22 20 21,.const 24 0,.sub 22 24 22])
  (.ifPos 22 (.atom (.const 23 1)) (.atom (.const 23 0)))

theorem sign_path {w : Window} {m : Memory} (a b : ℤ) (n : m 20 = a) (d : m 21 = b)
    (room : ctl < w.hi) (width : bits a+bits b ≤ (w.env 0).width) :
    ∃ u k, Steps w signCode m u k ∧ k ≤ 7 ∧ SameOutside ({22,23,24,256} : Finset ℕ) m u ∧
      u 23 = (if a*b < 0 then 1 else 0) := by
  let ops : Ops := [.mul 22 20 21,.const 24 0,.sub 22 24 22]
  let cells : Finset ℕ := {22,23,24,256}
  have prod := (Random.bits_mul_le a b).trans width
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have neg : bits (-(a*b)) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using prod
  have high : 256 < w.hi := room
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,n,d,prod,zero]; omega
  have writes : writesIn cells ops m := by simp [cells,ops,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let z := evalBlock ops m
  have flag : z 22 = -(a*b) := by simp [z,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,n,d]
  have test : bits (z 22) ≤ _ := flag ▸ neg
  have lit (t : ℤ) (h : bits t ≤ (w.env 0).width) :
      Steps w (.atom (.const (23 : Fin 256) t)) z (z.update 23 t) 1 := by
    apply Steps.atom _ (by intro j h; cases h)
    change (∀ i ∈ [23], i < w.hi) ∧ ∀ v ∈ [t], bits v ≤ _
    simp [h]; omega
  have fr := evalBlock_frame writes
  by_cases less : a*b < 0
  · have take := Steps.ifTrue (r := (22 : Fin 256)) (b := .atom (.const 23 0))
      (by change 0 < z 22; omega) room test (lit 1 (by (change 1 ≤ _; simp [Window.env])))
    exact ⟨_,_,(Steps.block _ safe).seq take,by decide,(fr.update (a := 23) (by decide) 1),by simp [less]⟩
  · have take := Steps.ifFalse (r := (22 : Fin 256)) (a := .atom (.const 23 1))
      (by change ¬0 < z 22; omega) room test (lit 0 zero)
    exact ⟨_,_,(Steps.block _ safe).seq take,by decide,
      ((fr.update (a := 23) (by decide) 0).update (a := ctl) (by decide) 1),
      by simp [less,Finsupp.update_apply,show ctl = 256 from rfl]⟩

end LinftySVP.Layered.Main.Impl.Build.RightCoset
