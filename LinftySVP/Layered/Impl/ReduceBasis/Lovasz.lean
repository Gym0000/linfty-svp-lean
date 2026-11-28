import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Proofs.C5.Arithmetic

/-! Strict Lovász test on the cached squared GS lengths and inner product.
It covers a zero first length under the total division convention as well. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Lovasz
open Algorithm Structured Kit C5

def margin (s u t : ℚ) : ℤ :=
  ((s.num*s.num)*u.den)*((t.den : ℤ)*t.den)*3 -
    ((s.num*u.num*s.den)*((t.den : ℤ)*t.den) + (t.num*t.num)*((s.den : ℤ)*s.den)*u.den)*4

private theorem numerator (s : ℚ) : (s.num : ℚ) = s*s.den :=
  (div_eq_iff (by exact_mod_cast s.den_ne_zero)).mp (Rat.num_div_den s)

theorem positive_iff (s u t : ℚ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 < margin s u t ↔ u+t^2/s < (3/4)*s := by
  have factor : (margin s u t : ℚ) =
      (3*s^2-4*(s*u+t^2))*((s.den : ℚ)^2*u.den*t.den^2) := by
    simp only [margin,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      numerator s,numerator u,numerator t]; ring
  have dp : (0:ℚ) < (s.den : ℚ)^2*u.den*t.den^2 := by positivity
  have clear : 0 < margin s u t ↔ 0 < 3*s^2-4*(s*u+t^2) := by
    rw [← mul_pos_iff_of_pos_right dp,← factor]; exact_mod_cast Iff.rfl
  rw [clear]
  by_cases z : s=0
  · subst s; simp [not_lt.mpr hu]; positivity
  have sp := lt_of_le_of_ne hs (Ne.symm z)
  have equality : ((3/4)*s-(u+t^2/s))*(4*s) = 3*s^2-4*(s*u+t^2) := by field_simp
  rw [← equality,mul_pos_iff_of_pos_right (by positivity : 0<4*s),sub_pos]

def ops : Ops := [
  .const 130 3, .const 131 4, .mul 132 125 125, .mul 133 120 120, .mul 133 133 123,
  .mul 133 133 132, .mul 133 133 130, .mul 134 120 122, .mul 134 134 121,
  .mul 134 134 132, .mul 135 124 124, .mul 136 121 121, .mul 135 135 136, .mul 135 135 123,
  .add 134 134 135, .mul 134 134 131, .sub 133 133 134]

def code : Text := block ops
def writes : Finset ℕ := Finset.Icc 130 136

theorem run {w : Window} {m : Memory} (s u t : ℚ) (B : ℕ)
    (ps : Rational.Pair m 120 s) (pu : Rational.Pair m 122 u) (pt : Rational.Pair m 124 t)
    (ws : Rational.Width s B) (wu : Rational.Width u B) (wt : Rational.Width t B)
    (room : 256<w.hi) (wide : 5*B+5≤(w.env 0).width) :
    let v := evalBlock ops m
    Steps w code m v 17 ∧ SameOutside writes m v ∧ v 133=margin s u t ∧ bits (v 133)≤5*B+5 := by
  obtain ⟨sn,sd⟩ := ps; change m 121=(s.den : ℤ) at sd
  obtain ⟨un,ud⟩ := pu; change m 123=(u.den : ℤ) at ud
  obtain ⟨tn,td⟩ := pt; change m 125=(t.den : ℤ) at td
  obtain ⟨sw,sw'⟩ := ws; obtain ⟨uw,uw'⟩ := wu; obtain ⟨tw,tw'⟩ := wt
  have sdw : addressBits s.den≤B := sw'
  have udw : addressBits u.den≤B := uw'
  have tdw : addressBits t.den≤B := tw'
  have m₁ := Random.bits_mul_le (t.den : ℤ) t.den
  have m₂ := Random.bits_mul_le s.num s.num
  have m₃ := Random.bits_mul_le (s.num*s.num) (u.den : ℤ)
  have m₄ := Random.bits_mul_le (s.num*s.num*(u.den : ℤ)) ((t.den : ℤ)*t.den)
  have m₅ := Random.bits_mul_le (s.num*s.num*(u.den : ℤ)*((t.den : ℤ)*t.den)) 3
  have m₆ := Random.bits_mul_le s.num u.num
  have m₇ := Random.bits_mul_le (s.num*u.num) (s.den : ℤ)
  have m₈ := Random.bits_mul_le (s.num*u.num*(s.den : ℤ)) ((t.den : ℤ)*t.den)
  have m₉ := Random.bits_mul_le t.num t.num
  have m₁₀ := Random.bits_mul_le (s.den : ℤ) s.den
  have m₁₁ := Random.bits_mul_le (t.num*t.num) ((s.den : ℤ)*s.den)
  have m₁₂ := Random.bits_mul_le ((t.num*t.num)*((s.den : ℤ)*s.den)) (u.den : ℤ)
  let left := s.num*s.num*(u.den : ℤ)*((t.den : ℤ)*t.den)*3
  let total := (s.num*u.num*(s.den : ℤ))*((t.den : ℤ)*t.den) + (t.num*t.num)*((s.den : ℤ)*s.den)*u.den
  have three : bits (3:ℤ)=2 := rfl
  have four : bits (4:ℤ)=3 := rfl
  have sum : bits total ≤ 5*B+1 := Random.bits_add_le _ _ (by omega) (by omega)
  have mul4 := Random.bits_mul_le total 4
  have finalWidth : bits (left-total*4) ≤ 5*B+5 := Random.bits_sub_le _ _ (by dsimp [left]; omega) (by omega)
  dsimp [total] at sum mul4
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,sn,sd,un,ud,tn,td]; omega
  have touched : writesIn writes ops m := by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress,writes]
  have val : evalBlock ops m 133=margin s u t := by
    simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sn,sd,un,ud,tn,td,margin]
  exact ⟨Steps.block _ safe,evalBlock_frame touched,val,val ▸ finalWidth⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Lovasz
